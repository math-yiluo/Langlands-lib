import Langlands.Endoscopy.Weighted.CoverLieSpectrum
import Langlands.Endoscopy.Weighted.CoverLieProjection
import Langlands.Endoscopy.Weighted.LocalExponentialProof
import Langlands.Endoscopy.Weighted.HyperspecialExponential.LieBound

/-! # Exponentiating the projection to the covering Lie algebra -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Matrix TensorProduct ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential

open GroupScheme GroupScheme.Lie LocalExp CharZeroLocalField LocalGalois
open scoped GroupScheme.Lie.FieldLie

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

section Intertwining

variable {K E : Type u} [Field K] [Field E] [Algebra K E] {m n : ℕ}

/-- An injective intertwiner carries geometric eigenvalues to geometric eigenvalues. -/
private theorem root_of_intertwining (A : Matrix (Fin m) (Fin m) K)
    (B : Matrix (Fin n) (Fin n) K) (f : (Fin m → K) →ₗ[K] (Fin n → K))
    (hi : Function.Injective f) (he : f ∘ₗ A.toLin' = B.toLin' ∘ₗ f)
    {z : E} (hz : (A.charpoly.map (algebraMap K E)).IsRoot z) :
    (B.charpoly.map (algebraMap K E)).IsRoot z := by
  rw [← Matrix.charpoly_map, root_iff_mulVec] at hz ⊢
  obtain ⟨v, hv, hn⟩ := hz
  obtain ⟨w, rfl⟩ := (coordinateTensorEquiv (k := K) (K := E) m).surjective v
  have hi' : Function.Injective (f.baseChange E) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hi
  have hn' : w ≠ 0 := fun h => hn (by rw [h, map_zero])
  have hw : A.toLin'.baseChange E w = z • w := by
    apply (coordinateTensorEquiv (k := K) (K := E) m).injective
    rw [coordinateTensorEquiv_baseChange, map_smul]
    exact hv
  have he' := congrArg (LinearMap.baseChange E) he
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at he'
  let e := coordinateTensorEquiv (k := K) (K := E) n
  refine ⟨e (f.baseChange E w), ?_, (map_ne_zero_iff e e.injective).mpr
    ((map_ne_zero_iff _ hi').mpr hn')⟩
  change Matrix.toLin' (B.map (algebraMap K E)) (e _) = _
  rw [← coordinateTensorEquiv_baseChange, ← LinearMap.comp_apply, ← he', LinearMap.comp_apply,
    hw, map_smul, map_smul]

variable {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- A central difference intertwines the two adjoint differentials. -/
theorem root_adjoint (i : H ⟶ G) (hi : Function.Injective (targetMapLinear i K))
    {X : Space G} {Y : Space H} (hc : ∀ Z : Space G, ⁅X - targetMapLinear i K Y, Z⁆ = 0)
    (c : FiniteCoordinates H m) (b : FiniteCoordinates G n)
    {z : E} (hz : (((adjointRepresentation c).tangentMatrix K Y.toMul).charpoly.map
      (algebraMap K E)).IsRoot z) :
    (((adjointRepresentation b).tangentMatrix K X.toMul).charpoly.map
      (algebraMap K E)).IsRoot z := by
  let a := c.equiv (CommAlgCat.of (CommRingCat.of K) K)
  let e := b.equiv (CommAlgCat.of (CommRingCat.of K) K)
  let f := targetMapLinear i K
  refine root_of_intertwining _ _ (e.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap)
    (e.injective.comp (hi.comp a.symm.injective)) ?_ hz
  apply LinearMap.ext
  intro v
  obtain ⟨U, rfl⟩ := a.surjective v
  change e (f (a.symm (adjointDifferentialLieHom c Y (a U)))) =
    adjointDifferentialLieHom b X (e (f (a.symm (a U))))
  have he := hc (f U)
  rw [sub_lie, sub_eq_zero] at he
  rw [adjointDifferentialLieHom_apply_bracket, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, adjointDifferentialLieHom_apply_bracket, he]
  exact congrArg e (targetMapLinear_lie i Y U)

end Intertwining

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Apply the torus estimate of the local exponential theorem to a tangent eigenvalue. -/
private theorem eigenvalue_bound [Smooth G.X.hom] (hb : WaldspurgerGroupBound F G)
    {X : Space G} (ht : IsTopNilpotent G X) {R : ℝ} (hr : 0 < R) (hr1 : R < 1) :
    letI := localNormedField F
    R ^ (residueChar F - 1) = ‖(residueChar F : F)‖ →
    ∀ n (ρ : MatrixRepresentation G (Fin n)) (z : AlgebraicClosure F),
      ((ρ.tangentMatrix F X.toMul).charpoly.map (algebraMap F (AlgebraicClosure F))).IsRoot z →
      spectralNorm F _ z < R := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := spectralNorm.normedField F (AlgebraicClosure F)
  let := spectralNorm.normedAlgebra F (AlgebraicClosure F)
  let : IsUltrametricDist (AlgebraicClosure F) := IsUltrametricDist.of_normedAlgebra F
  intro hrp n ρ z hz
  have hz1 := norm_root_lt_one (ht n ρ) hz
  rw [← Matrix.charpoly_map] at hz
  obtain ⟨T, j, hj, Y, hY⟩ := tangent_root_on_torus ρ X.toMul hz
  obtain ⟨L, _, _, hfin, hgal, hsplit⟩ := torusFiniteGaloisSplitting F T.toGrp hj.1
  let f : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  obtain ⟨e, _, he, _, hnum⟩ := lattice_bound (K := F) (L := L) (T := T) hb j hj.2.1 f hsplit
  let := Ramification.Wintenberger.localField_isPerfectResidueLocalField F
  exact torus_tangent_estimate (K := F) (L := L) (T := T) (ρ.restrict j)
    (residue_norm_lt_one F) (norm_pow_le_of_ord F (p := residueChar F) he)
    hnum hr hr1 hrp f hsplit Y z hY hz1

open scoped Matrix.Norms.Elementwise in
private theorem tendsto_of_exp {K : Type*} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hs : Summable (fun m : ℕ => (m.factorial : K)⁻¹ • A ^ m)) :
    Tendsto (fun m : ℕ => A ^ m) atTop (𝓝 0) := by
  have hl := hs.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at hl ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hl
  rw [norm_smul, norm_inv]
  have hne := norm_pos_iff.mpr (Nat.cast_ne_zero (R := K) |>.mpr (Nat.factorial_ne_zero m))
  exact le_mul_of_one_le_left (norm_nonneg _)
    (one_le_inv₀ hne |>.mpr (IsUltrametricDist.norm_natCast_le_one K _))

/-- The topologically nilpotent tangent on the ambient group gives a
topologically nilpotent tangent on the cover with a rational exponential. -/
theorem exists_exponential [Smooth G.X.hom] (hH : IsSimplyConnected H)
    (hb : WaldspurgerGroupBound F G) (i : H ⟶ G)
    (hi : Function.Injective (targetMapLinear i F)) {X : Space G} {Y : Space H}
    (hc : ∀ Z : Space G, ⁅X - targetMapLinear i F Y, Z⁆ = 0) (ht : IsTopNilpotent G X) :
    IsTopNilpotent H Y ∧ ∃ h, IsLieExponential H Y h := by
  have := hH.isSemisimple.isConnectedReductive.smooth
  obtain ⟨e, he, _, hd⟩ := IntegralExponential.dimension_bound hb
  have hdim : Module.finrank F (Space H) + 1 < residueChar F :=
    lt_of_le_of_lt (Nat.add_le_add_right ((LinearMap.finrank_le_finrank_of_injective hi).trans
      (Nat.le_mul_of_pos_right _ he)) _) hd
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := local_nonarchimedean F
  let := spectralNorm.normedField F (AlgebraicClosure F)
  let := spectralNorm.normedAlgebra F (AlgebraicClosure F)
  let : IsUltrametricDist (AlgebraicClosure F) := IsUltrametricDist.of_normedAlgebra F
  obtain ⟨R, hr, hr1, hrp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hp' : ‖(residueChar F : AlgebraicClosure F)‖ < 1 := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F)), norm_algebraMap']
    exact hp
  have hfac := factorial_bound (norm_nat_lt_one hp) hr hr1.le hrp
  have hs (n : ℕ) (ρ : MatrixRepresentation H (Fin n)) :
      Summable (fun m : ℕ => (m.factorial : F)⁻¹ • ρ.kernelDifferential F Y ^ m) := by
    have ha := eigenvalue_bound hb ht hr hr1 hrp _ (adjointRepresentation (finiteCoordinates G))
    have hspec := spectral_bound hH hp' hdim hr (finiteCoordinates H) Y.toMul
      (fun z hz => ha z (root_adjoint i hi hc _ _ hz)) ρ
    obtain ⟨w, hw, _⟩ := forward_spectral hr hr1.le hfac hp _ hspec
    exact hw.summable
  exact ⟨fun n ρ => tendsto_of_exp _ (hs n ρ), (exists_rational_exp Y hs).exists⟩

end Local

end Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential
