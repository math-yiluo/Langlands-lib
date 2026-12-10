import Langlands.Geometry.Manifold.ReductiveNilpotentAdjointCoordinates
import Langlands.Representation.Archimedean.NilpotentEulerChart

/-!
# Derived Euler differentiation in nilpotent adjoint coordinates

Dilation in the derived ideal, with the center held fixed, pulls back to normal
Euler dilation modulo an infinitesimal adjoint field.
-/

noncomputable section

open Filter LieAlgebra Module Set Topology
open scoped Manifold ContDiff
open Langlands.Algebra Langlands.Geometry.Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔰" => derivedSeries ℝ 𝔤 1
local notation "CenterModel" => groupCenterModel (G := G) I
local notation "DerivedModel" => groupDerivedModel (G := G) I

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable [LieAlgebra.IsKilling ℝ
  (GroupLieAlgebra I G ⧸ LieAlgebra.center ℝ (GroupLieAlgebra I G))]

/-- The linear Euler field which dilates the derived ideal and fixes the center. -/
def derivedEulerField : E →L[ℝ] E :=
  let C : End ℝ E := casimirDerivedProjection (K := ℝ) (L := 𝔤)
  LinearMap.toContinuousLinearMap C

omit [I.Boundaryless] [T2Space G] in
theorem derivedEulerField_apply (x : E) :
    derivedEulerField (G := G) I x = ((derivedPart (K := ℝ) (x : 𝔤) : 𝔰) : 𝔤) :=
  (coe_derivedPart (K := ℝ) (L := 𝔤) x).symm

omit [T2Space G] in
theorem commute_derivedEulerField_continuousLieAdjoint (z : E) :
    Commute (derivedEulerField (G := G) I) (continuousLieAdjoint (G := G) I z) := by
  apply ContinuousLinearMap.ext
  intro y
  let C := casimirDerivedProjection (K := ℝ) (L := 𝔤)
  let A := LieAlgebra.ad ℝ 𝔤 z
  let v : 𝔤 := y
  change derivedEulerField (G := G) I (continuousLieAdjoint (G := G) I z y) =
    continuousLieAdjoint (G := G) I z (derivedEulerField (G := G) I y)
  rw [continuousLieAdjoint_apply (G := G) I z y]
  change C (A y) = continuousLieAdjoint (G := G) I z (C y)
  rw [continuousLieAdjoint_apply (G := G) I z (C y)]
  change C (A v) = A (C v)
  have hmem : A v ∈ 𝔰 := by
    change _ ∈ (𝔰 : LieSubalgebra ℝ 𝔤).toSubmodule
    rw [coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨z, v, rfl⟩
  rw [casimirDerivedProjection_eq_self_of_mem_derived hmem]
  have hcy : v - C v ∈ LieAlgebra.center ℝ 𝔤 :=
    (centerQuotientLieHom_eq_zero_iff (L := 𝔤) _).mp (by
      rw [map_sub, centerQuotientLieHom_casimirDerivedProjection, sub_self])
  have h : A (v - C v) = 0 := hcy z
  rwa [map_sub, sub_eq_zero] at h

/-- The transported half Cartan element of the derived nilpotent data. -/
def derivedAdjointSliceCartan (h : DerivedModel) (P : Submodule ℝ E)
    (W : Submodule ℝ DerivedModel) (p : (P × CenterModel) × W) : E :=
  adjointSliceCartan (G := G) I (h : E) P _ (centerAdjoinedSliceParameters (G := G) I P W p)

theorem contDiff_derivedAdjointSliceCartan (h : DerivedModel) (P : Submodule ℝ E)
    (W : Submodule ℝ DerivedModel) :
    ContDiff ℝ ∞ (derivedAdjointSliceCartan (G := G) I h P W) :=
  (contDiff_adjointSliceCartan (G := G) I (h : E) P _).comp
    (centerAdjoinedSliceParameters (G := G) I P W).contDiff

private theorem fderiv_adjointNormalSliceWithCenter_vertical (x : E) {P : Submodule ℝ E}
    {W : Submodule ℝ DerivedModel} {e : OpenPartialHomeomorph ((P × CenterModel) × W) E}
    (he : ContDiffOn ℝ ∞ e e.source)
    (heq : EqOn (adjointNormalSliceWithCenter (G := G) I x P W) e e.source)
    {p : (P × CenterModel) × W} (hp : p ∈ e.source) (v : W) :
    fderiv ℝ e p (0, v) =
      groupTangentConjugation I (subspaceParameterProduct I P (-p.1.1) : G)
        ((v : DerivedModel) : E) := by
  let k (w : W) : (P × CenterModel) × W := (p.1, w)
  let j : W →L[ℝ] (P × CenterModel) × W := ContinuousLinearMap.inr ℝ (P × CenterModel) W
  let incl : W →L[ℝ] E := (groupDerivedModel (G := G) I).subtypeL.comp W.subtypeL
  let A : E →L[ℝ] E := groupTangentConjugation I (subspaceParameterProduct I P (-p.1.1) : G)
  have hk : HasFDerivAt k j p.2 :=
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) p.2)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hd : HasFDerivAt e (fderiv ℝ e p) (k p.2) :=
    ((he.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hd₂ : HasFDerivAt (fun w : W => A (x + ((p.1.2 : E) + incl w))) (A.comp incl) p.2 :=
    A.hasFDerivAt.comp p.2 ((incl.hasFDerivAt.const_add (p.1.2 : E)).const_add x)
  have hloc : (e : ((P × CenterModel) × W) → E) ∘ k =ᶠ[𝓝 p.2]
      fun w => A (x + ((p.1.2 : E) + incl w)) := by
    have hs : ∀ᶠ w in 𝓝 p.2, k w ∈ e.source :=
      hk.continuousAt.eventually (e.open_source.mem_nhds hp)
    filter_upwards [hs] with w hw
    exact (heq hw).symm.trans (adjointNormalSliceWithCenter_apply I x P W (k w))
  exact DFunLike.congr_fun ((hd.comp p.2 hk).unique (hd₂.congr_of_eventuallyEq hloc)) v

/-- The dilation in the derived normal variable written on its normed model. -/
def derivedNormalDilationCLM {x : 𝔤} (d : NilpotentNormalEulerData (derivedPart (K := ℝ) x))
    {W : Submodule ℝ DerivedModel}
    (hW : (W : Submodule ℝ ↥𝔰) = d.normal) : W →L[ℝ] W :=
  let e := LinearEquiv.ofEq W d.normal hW
  LinearMap.toContinuousLinearMap (e.symm.conj d.dilation)

/-- The normal dilation extended by zero along the orbit and central variables. -/
def derivedNormalEulerField {x : 𝔤} (d : NilpotentNormalEulerData (derivedPart (K := ℝ) x))
    {W : Submodule ℝ DerivedModel}
    (hW : (W : Submodule ℝ ↥𝔰) = d.normal) (P : Submodule ℝ E) :
    ((P × CenterModel) × W) →L[ℝ] ((P × CenterModel) × W) :=
  (ContinuousLinearMap.inr ℝ (P × CenterModel) W).comp
    ((derivedNormalDilationCLM I d hW).comp (ContinuousLinearMap.snd ℝ (P × CenterModel) W))

/-- The image of the derived normal dilation is the ambient derived Euler field
minus the infinitesimal action of the transported half Cartan element. -/
theorem fderiv_adjointNormalSliceWithCenter_normalEuler {x : 𝔤}
    (d : NilpotentNormalEulerData (derivedPart (K := ℝ) x))
    {W : Submodule ℝ DerivedModel}
    (hW : (W : Submodule ℝ ↥𝔰) = d.normal) {P : Submodule ℝ E}
    {e : OpenPartialHomeomorph ((P × CenterModel) × W) E}
    (he : ContDiffOn ℝ ∞ e e.source)
    (heq : EqOn (adjointNormalSliceWithCenter (G := G) I x P W) e e.source)
    {p : (P × CenterModel) × W} (hp : p ∈ e.source) :
    fderiv ℝ e p (derivedNormalEulerField I d hW P p) =
      derivedEulerField (G := G) I (e p) -
        continuousLieAdjoint (G := G) I (derivedAdjointSliceCartan I d.cartan P W p) (e p) := by
  change fderiv ℝ e p (0, derivedNormalDilationCLM I d hW p.2) = _
  rw [fderiv_adjointNormalSliceWithCenter_vertical I x he heq hp]
  let a : G := subspaceParameterProduct I P (-p.1.1)
  let φ := groupTangentConjugationLieEquiv I a
  let z : LieAlgebra.center ℝ 𝔤 := p.1.2
  let w : d.normal := LinearEquiv.ofEq W d.normal hW p.2
  let y : 𝔤 := x + ((z : 𝔤) + ((w : 𝔰) : 𝔤))
  let yD : 𝔰 := derivedPart (K := ℝ) x + (w : 𝔰)
  have hd : d.normal.subtype (d.dilation w) = yD - (1 / 2 : ℝ) • ⁅d.cartan, yD⁆ := by
    change (w : 𝔰) - (1 / 2 : ℝ) • ⁅d.cartan, (w : 𝔰)⁆ = _
    simp only [yD, lie_add, d.lie_cartan_eq, smul_add, smul_smul]
    module
  have hz : derivedPart (K := ℝ) (z : 𝔤) = 0 := by
    apply Subtype.ext
    exact (coe_derivedPart (K := ℝ) (z : 𝔤)).trans
      (casimirDerivedProjection_eq_zero_of_mem_center (L := 𝔤) z.property)
  have hy : derivedPart (K := ℝ) y = yD := by
    change derivedPart (K := ℝ) (x + ((z : 𝔤) + ((w : 𝔰) : 𝔤))) = yD
    rw [map_add, map_add, hz, zero_add, derivedPart_coe]
  have hbr : ⁅(d.cartan : 𝔤), y⁆ = ((⁅d.cartan, yD⁆ : 𝔰) : 𝔤) := by
    change LieAlgebra.ad ℝ 𝔤 (d.cartan : 𝔤) y = _
    rw [ad_eq_comp_derivedPart]
    change ((⁅derivedPart (K := ℝ) (d.cartan : 𝔤), derivedPart (K := ℝ) y⁆ : 𝔰) : 𝔤) = _
    rw [derivedPart_coe, hy]
  rw [← heq hp, continuousLieAdjoint_apply]
  change φ (d.normal.subtype (d.dilation w) : 𝔰) =
    casimirDerivedProjection (K := ℝ) (φ y) - ⁅(1 / 2 : ℝ) • φ d.cartan, φ y⁆
  rw [casimirDerivedProjection_apply_lieEquiv, ← coe_derivedPart, hy, hd,
    LieSubmodule.coe_sub, LieSubmodule.coe_smul, map_sub, map_smul,
    smul_lie, ← φ.map_lie, hbr]

end Langlands.Archimedean
