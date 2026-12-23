import Langlands.Endoscopy.Weighted.FacetHyperspecial
import Langlands.Endoscopy.Weighted.GeometricLatticeBaseChange
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint

/-! # Root lines of a test chart in the geometric lattice -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie ValuativeRel

universe i x y r u g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

/-- The adjoint action of an integral point of the base change of `C.B` to `O` preserves
membership in the geometric lattice, in both directions. -/
theorem LocalLevi.adjoint_mem_geometricLattice_iff (C : LocalLevi π ρ S)
    (O : Type u) [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K]
    [Algebra ↥𝒪[F] O] [Algebra ↥𝒪[F] K] [IsScalarTower ↥𝒪[F] O K] [IsScalarTower ↥𝒪[F] F K]
    (hO : ∀ z : K, 0 ≤ ν z ↔ ∃ o : O, algebraMap O K o = z)
    {g : rationalPoints (extG C.G)} (hg : g ∈ (C.B.baseChange O K).integralPoints)
    (y : Additive (lieKernel (extG C.G) K)) :
    Lie.kernelBaseChangeLinearEquiv F K C.G K
        (GroupScheme.adjoint (extG C.G) K (AffineWeil.sectionsCoeffEquiv K (extG C.G) g) y) ∈
        C.geometricLattice ↔
      Lie.kernelBaseChangeLinearEquiv F K C.G K y ∈ C.geometricLattice := by
  let N := C.B.baseChange O K
  have hmem (y : Additive (lieKernel (extG C.G) K)) :
      Lie.kernelBaseChangeLinearEquiv F K C.G K y ∈ C.geometricLattice ↔
        (GenericLie.equiv O (extG C.G)).symm y ∈ N.lieLattice := by
    rw [show C.geometricLattice = LocalModel.geometricLattice C.B from rfl,
      LocalModel.mem_geometricLattice_iff_baseChange C.B O C.smooth hO]
    change LocalModel.extendedLie O _ ∈ N.lieLattice ↔ _
    unfold LocalModel.extendedLie
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have hadj (h : rationalPoints (extG C.G)) (y : Additive (lieKernel (extG C.G) K)) :
      (GenericLie.equiv O (extG C.G)).symm
          (GroupScheme.adjoint (extG C.G) K (AffineWeil.sectionsCoeffEquiv K (extG C.G) h) y) =
        GenericLie.adjoint O h ((GenericLie.equiv O (extG C.G)).symm y) := by
    rw [GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply]
  rw [hmem, hmem, hadj]
  constructor
  · intro h
    have h' := N.adjoint_mem_lieLattice (inv_mem hg) h
    rwa [← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one] at h'
  · exact N.adjoint_mem_lieLattice hg

/-- A product of integral points of the base change of `C.B` to `O` is integral. -/
theorem LocalLevi.exists_integral_prod (C : LocalLevi π ρ S)
    (O : Type u) [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K]
    [Algebra ↥𝒪[F] O] [Algebra ↥𝒪[F] K] [IsScalarTower ↥𝒪[F] O K] [IsScalarTower ↥𝒪[F] F K]
    {J : Type*} (s : J → Lie.AffinePoints (extG C.G) K)
    (hs : ∀ j, ∃ g ∈ (C.B.baseChange O K).integralPoints,
      AffineWeil.sectionsCoeffEquiv K (extG C.G) g = s j) (l : List J) :
    ∃ g ∈ (C.B.baseChange O K).integralPoints,
      AffineWeil.sectionsCoeffEquiv K (extG C.G) g = (l.map s).prod := by
  induction l with
  | nil => exact ⟨1, one_mem _, map_one _⟩
  | cons j l ih =>
    obtain ⟨g, hg, hgs⟩ := hs j
    obtain ⟨h, hh, hhs⟩ := ih
    refine ⟨g * h, mul_mem hg hh, ?_⟩
    rw [map_mul, hgs, hhs, List.map_cons, List.prod_cons]

/-- **Root lines of a test chart.** Let `O` be a domain with fraction field `K` whose image in
`K` consists of the elements of nonnegative valuation. If every simple lift of the Kostant root
maps of `a` is the generic point of an integral point of the base change of `C.B` to `O`, then a
multiple `z • e.chart.root b` of a chart root vector lies in the geometric lattice exactly when
`z` has nonnegative valuation. -/
theorem TestPinning.smul_root_mem_iff_of_lift {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (O : Type u) [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K]
    [Algebra ↥𝒪[F] O] [Algebra ↥𝒪[F] K] [IsScalarTower ↥𝒪[F] O K] [IsScalarTower ↥𝒪[F] F K]
    (hO : ∀ z : K, 0 ≤ ν z ↔ ∃ o : O, algebraMap O K o = z)
    (hlift : ∀ j : a.p.base.support, ∃ g ∈ (C.B.baseChange O K).integralPoints,
      AffineWeil.sectionsCoeffEquiv K (extG C.G) g = a.m.simpleLift j)
    (b : (Set.univ : Set D.I)) (z : K) :
    z • e.chart.root b ∈ C.geometricLattice ↔ 0 ≤ ν z := by
  let kbc := Lie.kernelBaseChangeLinearEquiv F K C.G K
  obtain ⟨g, hg, hgs⟩ := LocalLevi.exists_integral_prod C O (fun j => a.m.simpleLift (e.b j))
    (fun j => hlift (e.b j)) (w.word b)
  let v := a.p.pinning.rootVector (e.b (w.start b))
  have hroot : (e.chart.root b : Additive (lieKernel C.G K)) = kbc (GroupScheme.adjoint (extG C.G) K
      (AffineWeil.sectionsCoeffEquiv K (extG C.G) g) v) := by
    change GroupScheme.adjoint C.G K 1 _ = _
    rw [map_one, Module.End.one_apply, hgs]
    rfl
  have key : (z • kbc (GroupScheme.adjoint (extG C.G) K
      (AffineWeil.sectionsCoeffEquiv K (extG C.G) g) v) : Additive (lieKernel C.G K)) ∈
        C.geometricLattice ↔ 0 ≤ ν z := by
    rw [← map_smul, ← map_smul, LocalLevi.adjoint_mem_geometricLattice_iff C O hO hg, map_smul]
    exact a.primitive (e.b (w.start b)) z
  change (z • (e.chart.root b : Additive (lieKernel C.G K))) ∈ C.geometricLattice ↔ 0 ≤ ν z
  rw [hroot]
  exact key

end Langlands.Endoscopy.Weighted.Facet
