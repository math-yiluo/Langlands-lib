import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Endoscopy.Weighted.FacetLatticeTopologyProof
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof
import Langlands.Endoscopy.Weighted.FacetFixer
import Langlands.GroupScheme.Dynamic.IwasawaDeterminantSignStatement

/-! # Integral adjoint position of the full fixer of a chart position -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped ValuativeRel Matrix TensorProduct

universe i x y r u w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.GroupScheme.Lie.FiniteCoordinates

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {d : ℕ} (c : FiniteCoordinates G d)
  (L : Type u) [Field L] [Algebra F L] (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- The weight parts commute with extension of scalars from `F` to `L`. -/
theorem weightPart_lieKernelMapLinear_base (n : ℤ) (Z : Additive (lieKernel G F)) :
    c.weightPart L ν n (lieKernelMapLinear G (Algebra.ofId F L) Z) =
      lieKernelMapLinear G (Algebra.ofId F L) (c.weightPart F ν n Z) := by
  apply (c.equiv (CommAlgCat.of (CommRingCat.of F) L)).injective
  have hv : ∀ Z : Additive (lieKernel G F), c.equiv (CommAlgCat.of (CommRingCat.of F) L)
      (lieKernelMapLinear G (Algebra.ofId F L) Z) =
        fun i => algebraMap F L (c.equiv (CommAlgCat.of (CommRingCat.of F) F) Z i) :=
    fun Z => c.naturality (CommAlgCat.ofHom (Algebra.ofId F L)) Z
  have hid : (GeneralLinear.weightProjector (ν ≫ adjointRepresentation c) n).map
      (algebraMap F F) = GeneralLinear.weightProjector (ν ≫ adjointRepresentation c) n := by
    ext; simp
  rw [weightPart, equiv_matrixEnd, hv, hv, weightPart, equiv_matrixEnd, hid]
  funext i
  exact (RingHom.map_mulVec (algebraMap F L) _ _ i).symm

end Langlands.GroupScheme.Lie.FiniteCoordinates

namespace Langlands.Endoscopy.Weighted.AdjointLattice

section Lattice

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V] [IsModuleTopology F V]
  [FiniteDimensional F V]

/-- A compact open `𝒪[F]`-submodule of a finite-dimensional vector space over a
nonarchimedean local field, with its module topology, is a lattice. -/
theorem isLattice_of_isCompact_of_isOpen (L : Submodule 𝒪[F] V)
    (hc : IsCompact (L : Set V)) (ho : IsOpen (L : Set V)) : L.IsLattice F := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : ContinuousSMul F V := IsModuleTopology.toContinuousSMul F V
  refine ⟨?_, eq_top_iff.mpr fun x _ => ?_⟩
  · let u := Module.finBasis F V
    let e := u.equivFun
    have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    obtain ⟨R, hR⟩ := (hc.image he).isBounded.exists_norm_le
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm F R
    have hc0 : c ≠ 0 := by
      rintro rfl
      have h0 := hR (e 0) ⟨0, L.zero_mem, rfl⟩
      rw [map_zero, norm_zero] at h0
      rw [norm_zero] at hc
      linarith
    refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range fun i => c • u i)) ?_
    intro z hz
    have hz' : z = ∑ i, (c⁻¹ * e z i) • (c • u i) := by
      conv_lhs => rw [← u.sum_equivFun z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      change e z i • u i = _
      congr 1
      field_simp
    rw [hz']
    refine Submodule.sum_mem _ fun i _ => ?_
    have hle : ‖c⁻¹ * e z i‖ ≤ 1 := by
      rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.mpr hc0)]
      exact ((norm_le_pi_norm (e z) i).trans (hR (e z) ⟨z, hz, rfl⟩)).trans hc.le
    have hint : c⁻¹ * e z i ∈ 𝒪[F] := by
      have := (LocalGalois.localNormedField_le F (c⁻¹ * e z i) 1).mp (by simpa using hle)
      rw [map_one] at this
      exact this
    have hs := Submodule.smul_mem (Submodule.span 𝒪[F] (Set.range fun i => c • u i))
      (⟨_, hint⟩ : 𝒪[F]) (Submodule.subset_span ⟨i, rfl⟩)
    exact hs
  · have hcont : Continuous fun a : F => a • x := continuous_id.smul continuous_const
    have hmem : (fun a : F => a • x) ⁻¹' (L : Set V) ∈ nhds (0 : F) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using ho.mem_nhds L.zero_mem)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
    obtain ⟨a, ha0, haε⟩ := NormedField.exists_norm_lt F hε
    have hax : a • x ∈ L := hball (by simpa using haε)
    have hne : a ≠ 0 := norm_pos_iff.mp ha0
    simpa only [inv_smul_smul₀ hne] using
      (Submodule.span F (L : Set V)).smul_mem a⁻¹ (Submodule.subset_span hax)

end Lattice

section Coordinates

open GroupScheme GroupScheme.Lie
open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

local notation "V" => Additive (lieKernel G F)
local notation "A₀" => CommAlgCat.of (CommRingCat.of F) F

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership in a lattice is integrality of the coordinates in the extension of a basis of
the lattice. -/
theorem mem_iff_basis (L : Submodule 𝒪[F] V) [L.IsLattice F] {d : ℕ}
    (b : Module.Basis (Fin d) 𝒪[F] L) (v : V) :
    v ∈ L ↔ ∀ j, (b.extendOfIsLattice F).equivFun v j ∈ 𝒪[F] := by
  let e := (b.extendOfIsLattice F).equivFun
  have hsum (c : Fin d → F) : e.symm c = ∑ j, c j • (b j : V) := by
    simp [e, Module.Basis.equivFun_symm_apply, Module.Basis.extendOfIsLattice_apply]
  constructor
  · intro hv
    let x : L := ⟨v, hv⟩
    have hx : e.symm (fun j => algebraMap 𝒪[F] F (b.repr x j)) = v := by
      rw [hsum]
      conv_rhs => rw [show v = (x : V) from rfl, ← b.sum_repr x]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul_of_tower, algebraMap_smul]
    change ∀ j, e v j ∈ 𝒪[F]
    rw [← hx, e.apply_symm_apply]
    exact fun j => (b.repr x j).2
  · intro h
    rw [← e.symm_apply_apply v, hsum]
    exact L.sum_mem fun j _ => L.smul_mem (⟨e v j, h j⟩ : 𝒪[F]) (b j).2

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The rational coordinates of `finiteCoordinatesOfBasis` are the coordinates in the basis. -/
theorem equiv_finiteCoordinatesOfBasis [LocallyOfFiniteType G.X.hom] {d : ℕ}
    (b : Module.Basis (Fin d) F V) (x : V) :
    (finiteCoordinatesOfBasis G b).equiv A₀ x = b.equivFun x := by
  have ht : kernelScalarExtension G F (1 ⊗ₜ[F] x) = x := by
    rw [kernelScalarExtension_tmul, one_smul]
    exact Additive.toMul.injective (lieKernelMap_id G x.toMul)
  change (b.baseChange F).equivFun ((kernelScalarExtension G F).symm x) = _
  rw [show (kernelScalarExtension G F).symm x = 1 ⊗ₜ[F] x from
    (kernelScalarExtension G F).symm_apply_eq.mpr ht.symm]
  funext i
  simp [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul]

/-- Finite coordinates of `Lie G` in which a given lattice is exactly the set of vectors with
integral coordinates. -/
theorem exists_coordinates [LocallyOfFiniteType G.X.hom] (L : Submodule 𝒪[F] V)
    [L.IsLattice F] :
    ∃ c : FiniteCoordinates G (Module.finrank F V),
      ∀ x : V, x ∈ L ↔ ∀ j, c.equiv A₀ x j ∈ 𝒪[F] := by
  let b := Module.finBasis 𝒪[F] L
  have hdim : Module.finrank 𝒪[F] L = Module.finrank F V := by
    rw [Module.finrank_eq_card_basis (b.extendOfIsLattice F), Fintype.card_fin]
  let b' := b.reindex (finCongr hdim)
  refine ⟨finiteCoordinatesOfBasis G (b'.extendOfIsLattice F), fun x => ?_⟩
  rw [mem_iff_basis L b', equiv_finiteCoordinatesOfBasis]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- In coordinates in which a lattice is exactly the set of integral coordinate vectors, a
matrix carrying the coordinate vectors of lattice vectors to coordinate vectors of lattice
vectors has integral entries. -/
theorem integral_of_preserves {d : ℕ} (c : FiniteCoordinates G d) (L : Submodule 𝒪[F] V)
    (hc : ∀ x, x ∈ L ↔ ∀ j, c.equiv A₀ x j ∈ 𝒪[F]) (M : Matrix (Fin d) (Fin d) F)
    (hM : ∀ x ∈ L, ∃ y ∈ L, M *ᵥ c.equiv A₀ x = c.equiv A₀ y) :
    ∀ i j, M i j ∈ 𝒪[F] := by
  intro i j
  let x := (c.equiv A₀).symm (Pi.single j 1)
  have he : c.equiv A₀ x = Pi.single j 1 := (c.equiv A₀).apply_symm_apply _
  have hx : x ∈ L := by
    rw [hc, he]
    intro l
    by_cases hlj : l = j <;> simp [hlj]
  obtain ⟨y, hy, hxy⟩ := hM x hx
  have hp := (hc y).mp hy i
  rw [← hxy, he, Matrix.mulVec_single_one] at hp
  exact hp

/-- **Integral adjoint position from a lattice.** If a lattice in `Lie G` is preserved by the
adjoint action of every element of `K'` and by every weight part, in any finite coordinates, of
the cocharacter `ν`, then `K'` and `ν` are in integral adjoint position. -/
theorem adjointIntegralPosition_of_isLattice [LocallyOfFiniteType G.X.hom]
    (L : Submodule 𝒪[F] V) [L.IsLattice F] (K' : Subgroup (rationalPoints G))
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hK : ∀ g ∈ K', ∀ x ∈ L, GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x ∈ L)
    (hν : ∀ {N : ℕ} (c : FiniteCoordinates G N) (n : ℤ), ∀ x ∈ L, c.weightPart F ν n x ∈ L) :
    Dynamic.AdjointIntegralPosition K' ν := by
  classical
  obtain ⟨c, hc⟩ := exists_coordinates L
  refine ⟨_, c, fun g hg => ?_, fun a => ?_⟩
  · apply integral_of_preserves c L hc
    intro x hx
    refine ⟨GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x, hK g hg x hx, ?_⟩
    rw [← MatrixRepresentation.affineAction_apply]
    exact adjointRepresentation_affineAction c A₀ _ x
  · apply integral_of_preserves c L hc
    intro x hx
    refine ⟨c.weightPart F ν a x, hν c a x hx, ?_⟩
    have hid : (GeneralLinear.weightProjector (ν ≫ adjointRepresentation c) a).map
        (algebraMap F F) = GeneralLinear.weightProjector (ν ≫ adjointRepresentation c) a := by
      ext; simp
    rw [FiniteCoordinates.weightPart, FiniteCoordinates.equiv_matrixEnd, hid]

end Coordinates

end Langlands.Endoscopy.Weighted.AdjointLattice

namespace Langlands.Endoscopy.Weighted.Facet

open GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

attribute [local instance] lieSpaceTop

variable {D : BasedDatum.{i,x,y}} {R S T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
private local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

/-- Integral elements of `F` have nonnegative valuation in the separable closure. -/
theorem ord_algebraMap_nonneg (a : 𝒪[F]) : 0 ≤ ord (algebraMap F K a) := by
  have hle : ‖algebraMap F K a‖ ≤ Real.exp (-(((0 : ℝ)) * LocalField.localLogScale F)) := by
    rw [zero_mul, neg_zero, Real.exp_zero, norm_algebraMap', ← norm_one (α := F)]
    exact (LocalGalois.localNormedField_le F (a : F) 1).mpr (by rw [map_one]; exact a.2)
  simpa using (FixerTopology.le_ord_iff (F := F) 0 (algebraMap F K a)).mpr hle

namespace Chart

variable (C : Chart R P)

local instance spaceScalarTower : IsScalarTower 𝒪[F] F (RationalLie.Space C.G) :=
  ⟨fun a b X => mul_smul (a : F) b X⟩

/-- Scaling by an element of nonnegative valuation preserves every split bound. -/
theorem splitBound_smul_of_nonneg {v : ToralPoint D ℚ} {d : ℚ} {c : K} (hc : 0 ≤ ord c)
    {X : Additive (lieKernel C.G K)} (hX : C.splitBound v d X) : C.splitBound v d (c • X) := by
  have key : ∀ (b : ℚ) (z : K), ((b : ℝ) : WithTop ℝ) ≤ ord z →
      ((b : ℝ) : WithTop ℝ) ≤ ord (c * z) := by
    intro b z hz
    rw [AddValuation.map_mul]
    simpa using add_le_add hc hz
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · rw [map_smul, Prod.smul_fst, LinearMap.smul_apply, smul_eq_mul]
    exact key _ _ (hX.1 χ)
  · rw [map_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    exact key _ _ (hX.2 a)

/-- The **depth-zero lattice** at `v`: the rational Lie vectors whose extension to the
separable closure satisfies the split bounds of depth `0` at `v`. -/
def depthZeroLattice (v : ToralPoint D ℚ) : Submodule 𝒪[F] (RationalLie.Space C.G) where
  carrier := {X | C.splitBound v 0 (GeometricLie.extend K C.G X).val}
  zero_mem' := by
    change C.splitBound v 0 (lieKernelMapLinear C.G (Algebra.ofId F K) 0)
    rw [map_zero]
    exact C.splitBound_zero v 0
  add_mem' := by
    intro X X' hX hX'
    change C.splitBound v 0 (lieKernelMapLinear C.G (Algebra.ofId F K) (X + X'))
    rw [map_add]
    exact C.splitBound_add hX hX'
  smul_mem' := by
    intro a X hX
    change C.splitBound v 0 (lieKernelMapLinear C.G (Algebra.ofId F K) ((a : F) • X))
    rw [LinearMap.map_smulₛₗ]
    exact C.splitBound_smul_of_nonneg (ord_algebraMap_nonneg a) hX

theorem mem_depthZeroLattice {v : ToralPoint D ℚ} {X : RationalLie.Space C.G} :
    X ∈ C.depthZeroLattice v ↔ C.splitBound v 0 (GeometricLie.extend K C.G X).val :=
  Iff.rfl

/-- In any tame coordinates, the depth-zero lattice is the coordinate lattice of depth `0`. -/
theorem coe_depthZeroLattice (f : C.Coordinates) (v : ToralPoint D ℚ) :
    (C.depthZeroLattice v : Set (RationalLie.Space C.G)) = f.lattice v 0 := by
  ext X
  exact f.splitBound_iff v 0 X

/-- The depth-zero lattice is a lattice. -/
theorem isLattice_depthZeroLattice (f : C.Coordinates) (v : ToralPoint D ℚ) :
    (C.depthZeroLattice v).IsLattice F := by
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  obtain ⟨ho, hc, -⟩ := latticeTopology f v 0
  rw [← C.coe_depthZeroLattice f v] at ho hc
  exact AdjointLattice.isLattice_of_isCompact_of_isOpen _ hc ho

/-- A rational point fixing the position preserves the depth-zero lattice. -/
theorem adjoint_mem_depthZeroLattice {v : ToralPoint D ℚ} {g : rationalPoints C.G}
    (hg : C.Fixes v g) {X : RationalLie.Space C.G} (hX : X ∈ C.depthZeroLattice v) :
    GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g) X ∈
      C.depthZeroLattice v := by
  change C.splitBound v 0 (GeometricLie.extend K C.G (g • X)).val
  rw [C.extend_smul g X]
  exact ((hg.2 0 _).mpr hX)

namespace Restricts

variable {C : Chart R P} {L : Chart T P} {h : T ⊆ R} {l : L.G ⟶ C.G} (hl : C.Restricts L h l)
  {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}
include hl

/-- The chart torus points lie in the dynamic centralizer of `ν` when it is the restricting
subgroup. -/
theorem point_mem_centralizer (hL : SubgroupFunctor.range l = Dynamic.centralizer ν)
    (s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    C.point s ∈ (Dynamic.centralizer ν).carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) K))) := by
  obtain ⟨b, hb, -⟩ := hl.torus s
  rw [← hL]
  exact SubgroupFunctor.mem_range.mpr ⟨L.point b, hb⟩

/-- Toral chart vectors lie in the geometric Lie algebra of the restricting subgroup. -/
theorem expand_toral_mem_range (H : ToralPoint D K) :
    C.expand (H, 0) ∈ LinearMap.range (Lie.targetMapLinear l K) := by
  have h0 : insertRoots h (0 : T → K) = 0 := by
    funext a
    unfold insertRoots
    split_ifs <;> rfl
  refine ⟨L.expand (H, 0), ?_⟩
  rw [hl.expand H 0, h0]

/-- The geometric Lie algebra of the restricting subgroup is the weight-zero part, in any
finite coordinates. -/
theorem weightPart_of_mem_range (hL : SubgroupFunctor.range l = Dynamic.centralizer ν) {N : ℕ}
    (c : Lie.FiniteCoordinates C.G N) {X : Additive (lieKernel C.G K)}
    (hX : X ∈ LinearMap.range (Lie.targetMapLinear l K)) (n : ℤ) :
    c.weightPart K ν n X = if n = 0 then X else 0 := by
  have : IsClosedImmersion l.hom.hom.left := hl.closed
  have hr : (Dynamic.centralizer ν).IsRepresentedBy l := ⟨Over.mono_of_mono_left _, hL⟩
  have hj : LinearMap.range (Lie.targetMapLinear l F) =
      weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) 0) := by
    ext Z
    rw [mem_range_of_represented_iff hr]
    exact (dynamicLie F C.G ν Z.toMul).1
  have hspan := Lie.range_targetMapLinear_le_span K l _ hj.le hX
  clear hX
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Z, hZ, rfl⟩ := hx
    exact c.weightPart_lieKernelMapLinear K ν hZ n
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy]
    split_ifs <;> simp
  | smul a x _ hx =>
    rw [map_smul, hx]
    split_ifs <;> simp

/-- Every weight part of `ν`, in any finite coordinates, preserves every split bound. -/
theorem splitBound_weightPart (hL : SubgroupFunctor.range l = Dynamic.centralizer ν) {N : ℕ}
    (c : Lie.FiniteCoordinates C.G N) (n : ℤ) {v : ToralPoint D ℚ} {d : ℚ}
    {X : Additive (lieKernel C.G K)} (hX : C.splitBound v d X) :
    C.splitBound v d (c.weightPart K ν n X) := by
  refine C.splitBound_of_select _ ?_ (fun s => ?_) (decide (n = 0)) (fun H => ?_) hX
  · rw [Lie.FiniteCoordinates.weightPart_mul]
    simp
  · exact c.weightPart_mul_adjoint_of_mem_centralizer K ν _ (hl.point_mem_centralizer hL s) n
  · rw [hl.weightPart_of_mem_range hL c (hl.expand_toral_mem_range H) n]
    by_cases hn : n = 0 <;> simp [hn]

/-- **Integral adjoint position of a chart fixer.** Let `C` restrict to a chart `L` along
`l`, whose image is the dynamic centralizer of a cocharacter `ν`. Then every subgroup of
rational points fixing the position `v` is in integral adjoint position with `ν`. -/
theorem adjointIntegralPosition (hL : SubgroupFunctor.range l = Dynamic.centralizer ν)
    (f : C.Coordinates) (v : ToralPoint D ℚ) (K' : Subgroup (rationalPoints C.G))
    (hK : ∀ g ∈ K', C.Fixes v g) : Dynamic.AdjointIntegralPosition K' ν := by
  have := C.isLattice_depthZeroLattice f v
  refine AdjointLattice.adjointIntegralPosition_of_isLattice (C.depthZeroLattice v) K' ν
    (fun g hg X hX => C.adjoint_mem_depthZeroLattice (hK g hg) hX) (fun c n X hX => ?_)
  change C.splitBound v 0 (lieKernelMapLinear C.G (Algebra.ofId F K) (c.weightPart F ν n X))
  rw [← c.weightPart_lieKernelMapLinear_base K ν n X]
  exact hl.splitBound_weightPart hL c n hX

end Restricts

end Chart

variable {t : Transport R k} {v₀ : ToralPoint D ℚ} {I : Set D.I} {W : Words I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- **Integral adjoint position of the base fixer.** The integral points of the base model
of `Y` are in integral adjoint position with every cocharacter whose dynamic centralizer is
the Levi `M` of `Y`. -/
theorem Inherited.adjointIntegralPosition (Y : Inherited t S W v₀ e P)
    {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G}
    (hL : SubgroupFunctor.range Y.i = Dynamic.centralizer ν) :
    Dynamic.AdjointIntegralPosition Y.base.model.integralPoints ν :=
  Y.levi.adjointIntegralPosition hL Y.f v₀ _ fun g hg => (Y.base.points g).mp hg

end Langlands.Endoscopy.Weighted.Facet
