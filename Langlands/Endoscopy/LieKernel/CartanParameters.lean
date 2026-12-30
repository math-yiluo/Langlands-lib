import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.TorusHeightBallVolume
import Langlands.GroupScheme.MatrixRepresentation.TorusCharacterDiagonalization
import Langlands.GroupScheme.MatrixRepresentation.RationalDualConjugateIrreducibility
import Langlands.Representation.Aubert.General.RationalPositiveCartanCoverProof
import Langlands.Representation.Aubert.General.RationalCartanLatticeModel
import Langlands.Representation.Plancherel.ParabolicCharacterDecayProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Uniformizer parameters for the adjoint action -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanTruncation
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarishChandraSchwartz Filter _root_.Topology
open Aubert.General Aubert.General.RationalPointFamily BruhatTits.SpecialCompact
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances Pointwise Matrix

universe u

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Forget dominance and absorb the finite set into the compact factors. -/
theorem compact_cover (hG : IsConnectedReductive G) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S) (hν : IsGenericCocharacter i ν) :
    ∃ R : Set (rationalPoints G), IsCompact R ∧ ∀ g : rationalPoints G,
      ∃ u ∈ R, ∃ v ∈ R, ∃ y : cocharacterLattice S,
        g = u * uniformizerPowers i (.ofAdd y) * v := by
  let := hi.isSplitSubtorus.mono
  obtain ⟨D, x, Z, j, s, -, hrep, hsj, h, -, hprops, -, -, hcartan, -⟩ :=
    jointSpecialCompactBasisExistence F G hG S i hi ν hν
  obtain ⟨J, hJ⟩ := rationalPositiveCartanCover F G S i ν D x Z j s h hrep hsj hcartan
  have hK : IsCompact (D.specialCompactSubgroup x : Set (rationalPoints G)) := hprops.2.1.1
  have hC := (J.finite_toSet.image (fun t => t.val)).isCompact
  refine ⟨_, (hK.mul hC).union hK, fun g => ?_⟩
  obtain ⟨k, l, f, a, hk, hl, hf, ⟨⟨y, rfl⟩, -⟩, hg⟩ := hJ g
  exact ⟨k * f.val, Or.inl ⟨k, hk, f.val, ⟨f, hf, rfl⟩, rfl⟩, l, Or.inr hl, y.toAdd, hg⟩

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] in
private theorem injective_parameters (i : S.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    (x y : cocharacterLattice S)
    (h : uniformizerPowers i (.ofAdd x) = uniformizerPowers i (.ofAdd y)) : x = y := by
  have : Mono i.hom.hom := hi.isSplitSubtorus.2.mono_overHom
  have hxy : CocharacterUniformizer.latticeSection F S (.ofAdd x) =
      CocharacterUniformizer.latticeSection F S (.ofAdd y) := (cancel_mono i.hom.hom).mp h
  let := CocharacterUniformizer.latticePairing_isPerfPair F S hi.isSplitSubtorus.1
  apply (LinearMap.IsPerfPair.bijective_right (latticePairing S)).injective
  apply LinearMap.ext
  intro α
  change latticePairing S α x = latticePairing S α y
  rw [← CocharacterUniformizer.rationalCharacterValuation_latticeSection F S α x,
    ← CocharacterUniformizer.rationalCharacterValuation_latticeSection F S α y, hxy]

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] in
private theorem power_matrix {n : Type} [Fintype n] [DecidableEq n] {ρ : MatrixRepresentation G n}
    {i : S.toGrp ⟶ G} {χ : n → rationalCharacters S.toGrp}
    (h : ρ.HasTorusCharacterDiagonal i χ) (y : cocharacterLattice S) :
    (ρ.rationalMatrix (uniformizerPowers i (.ofAdd y)) : Matrix n n F) =
      Matrix.diagonal (fun j => (SplitTorusValuation.uniformizerUnit F : F) ^
        latticePairing S ((rationalCharacters.equivCharacterLattice S) (χ j)) y) := by
  refine (congrArg Units.val (h.latticeSection y)).trans ?_
  rw [GeneralLinear.coe_diagonalUnits]
  simp only [Units.val_zpow_eq_zpow_val]

/-- Distinct lattice points are separated by double cosets of a single compact
open subgroup. Only the diagonal entries of the small matrices are needed. -/
theorem separated_parameters (i : S.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    {N : ℕ} (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ) :
    ∃ K : Subgroup (rationalPoints G), IsCompact (K : Set (rationalPoints G)) ∧
      IsOpen (K : Set (rationalPoints G)) ∧ ∀ x y : cocharacterLattice S,
        uniformizerPowers i (.ofAdd x) ∈
          DoubleCoset.doubleCoset (uniformizerPowers i (.ofAdd y)) K K → x = y := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  have : Mono ρ.hom.hom := hρ.mono_overHom
  obtain ⟨q, χ, hχ⟩ := ρ.exists_hasTorusCharacterDiagonal i hi.isSplitSubtorus.1
  let σ := ρ.conjugate q
  have hσ : Function.Injective σ.rationalMatrix := by
    intro x y h
    unfold σ at h
    rw [MatrixRepresentation.conjugate_rationalMatrix, MatrixRepresentation.conjugate_rationalMatrix,
      mul_left_inj, mul_right_inj] at h
    exact ρ.rationalMatrix_injective h
  have hU : ∀ᶠ k in 𝓝 (1 : rationalPoints G), ∀ j : Fin N,
      ‖(σ.rationalMatrix k).val j j‖ = 1 := by
    refine eventually_all.mpr fun j => ?_
    have ht := ((σ.continuous_rationalMatrix_entry j j).sub (continuous_const (y := (1 : F)))).norm
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (a := (1 : ℝ)) (by simp))] with k hk
    change ‖(σ.rationalMatrix k).val j j - 1‖ < 1 at hk
    have he : ‖(σ.rationalMatrix k).val j j‖ = ‖-(1 : F)‖ :=
      IsUltrametricDist.norm_eq_of_add_norm_lt_max (by
        rw [← sub_eq_add_neg, norm_neg, norm_one]; exact hk.trans_le (le_max_right _ _))
    simpa using he
  obtain ⟨K, hK, hsub⟩ := (Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (rationalPoints G)).mp (BruhatTits.rationalPoint_isLocallyProfinite F G) |>.2 _ hU
  refine ⟨K.toSubgroup, hK, K.isOpen, fun x y h => ?_⟩
  obtain ⟨k, hk, l, hl, he⟩ := DoubleCoset.mem_doubleCoset.mp h
  have hk' := hsub hk
  have hl' := hsub (K.inv_mem hl)
  have heq : uniformizerPowers i (.ofAdd x) * l⁻¹ = k * uniformizerPowers i (.ofAdd y) := by
    rw [he, mul_inv_cancel_right]
  have hm := congrArg (fun g => (σ.rationalMatrix g).val) heq
  simp only [map_mul, Units.val_mul, σ, power_matrix hχ] at hm
  apply injective_parameters i hi x y
  apply hσ
  apply Units.ext
  rw [power_matrix hχ, power_matrix hχ]
  apply congrArg Matrix.diagonal
  funext j
  have hd := congrArg (fun m : Matrix (Fin N) (Fin N) F => ‖m j j‖) hm
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, norm_mul, norm_zpow] at hd
  rw [hl' j, hk' j, mul_one, one_mul] at hd
  have hp : ‖(SplitTorusValuation.uniformizerUnit F : F)‖ < 1 :=
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
      (SplitTorusValuation.tendsto_uniformizerUnit_pow_zero F)
  exact congrArg _ (zpow_right_injective₀ (norm_pos_iff.mpr (Units.ne_zero _)) hp.ne hd)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem coord_change {n : Type} [Fintype n] [DecidableEq n] (ρ : MatrixRepresentation G n)
    (q : rationalPoints (GeneralLinear.groupScheme n (CommRingCat.of F))) :
    ∃ P : (n → F) ≃ₗ[F] (n → F), ∀ g : rationalPoints G, ∀ v : n → F,
      P ((ρ.rationalMatrix g).val *ᵥ v) = ((ρ.conjugate q).rationalMatrix g).val *ᵥ P v := by
  let Q := (MatrixRepresentation.standard n (CommRingCat.of F)).rationalMatrix q
  refine ⟨(Matrix.GeneralLinearGroup.toLin Q).toLinearEquiv, fun g v => ?_⟩
  change Q.val *ᵥ ((ρ.rationalMatrix g).val *ᵥ v) =
    ((ρ.conjugate q).rationalMatrix g).val *ᵥ (Q.val *ᵥ v)
  rw [MatrixRepresentation.conjugate_rationalMatrix, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change (Q * ρ.rationalMatrix g).val *ᵥ v = (Q * ρ.rationalMatrix g * Q⁻¹ * Q).val *ᵥ v
  rw [inv_mul_cancel_right]

/-- Weight coordinates for the inverse adjoint action of the uniformizer powers. -/
theorem adjoint_coordinates (i : S.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) :
    ∃ (N : ℕ) (w : Fin N → cocharacterLattice S →+ ℤ) (e : Space G ≃ₗ[F] (Fin N → F)),
      ∀ (y : cocharacterLattice S) (v : Space G) (j : Fin N),
        e ((uniformizerPowers i (.ofAdd y))⁻¹ • v) j =
          (SplitTorusValuation.uniformizerUnit F : F) ^ (-w j y) * e v j := by
  let ρ := Lie.adjointRepresentation (Lie.finiteCoordinates G)
  obtain ⟨q, χ, hχ⟩ := ρ.exists_hasTorusCharacterDiagonal i hi.isSplitSubtorus.1
  obtain ⟨P, hP⟩ := coord_change ρ q
  let w := fun j => (latticePairing S ((rationalCharacters.equivCharacterLattice S) (χ j))).toAddMonoidHom
  refine ⟨_, w, (Lie.coordinateEquiv (Lie.finiteCoordinates G) F).trans P, fun y v j => ?_⟩
  rw [← map_inv, ← ofAdd_neg, LinearEquiv.trans_apply, OrbitMeasuresProof.coord_smul,
    hP, power_matrix hχ, Matrix.mulVec_diagonal, map_neg]
  rfl

end Langlands.Endoscopy.LieKernel.CartanTruncation
