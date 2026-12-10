import Langlands.Algebra.ReductiveNormalSpace
import Langlands.Geometry.Manifold.NilpotentAdjointCoordinates
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Nilpotent adjoint coordinates with central parameters

The central directions are coordinates along the bounded nilpotent
rank set, and only the normal variables in the derived ideal must
vanish on that set.
-/

noncomputable section

open Filter Function LieAlgebra Module Set TopologicalSpace
open scoped ContDiff Manifold Topology
open Langlands.Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔰" => derivedSeries ℝ 𝔤 1
local notation "adModel(" x ")" => (LieAlgebra.ad ℝ 𝔤 x : End ℝ E)

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- The center as a submodule of the normed model. -/
abbrev groupCenterModel : Submodule ℝ E :=
  LieSubmodule.toSubmodule (M := 𝔤) (LieAlgebra.center ℝ 𝔤)

/-- The derived ideal as a submodule of the normed model. -/
abbrev groupDerivedModel : Submodule ℝ E :=
  LieSubmodule.toSubmodule (M := 𝔤) 𝔰

local notation "CenterModel" => groupCenterModel (G := G) I
local notation "DerivedModel" => groupDerivedModel (G := G) I

variable [LieAlgebra.IsKilling ℝ
  (GroupLieAlgebra I G ⧸ LieAlgebra.center ℝ (GroupLieAlgebra I G))]

private abbrev centerAdjoinedNormalModel (W : Submodule ℝ DerivedModel) : Submodule ℝ E :=
  centerAdjoinedNormal (L := 𝔤) W

/-- Rearrange the central and derived normal coordinates as a whole
normal variable in the adjoint chart. -/
def centerAdjoinedSliceParameters (P : Submodule ℝ E) (W : Submodule ℝ DerivedModel) :
    ((P × CenterModel) × W) ≃L[ℝ] P × centerAdjoinedNormalModel I W :=
  (ContinuousLinearEquiv.prodAssoc ℝ P CenterModel W).trans
    ((ContinuousLinearEquiv.refl ℝ P).prodCongr
      (show (CenterModel × W) ≃ₗ[ℝ] centerAdjoinedNormalModel I W from
        centerAdjoinedNormalEquiv (L := 𝔤) W).toContinuousLinearEquiv)

/-- The adjoint slice with a tangential parameter for the central
direction and a normal parameter in the derived ideal. -/
def adjointNormalSliceWithCenter (x : E) (P : Submodule ℝ E) (W : Submodule ℝ DerivedModel)
    (p : (P × CenterModel) × W) : E :=
  adjointNormalSlice (G := G) I x P _ (centerAdjoinedSliceParameters (G := G) I P W p)

theorem adjointNormalSliceWithCenter_apply (x : E) (P : Submodule ℝ E)
    (W : Submodule ℝ DerivedModel) (p : (P × CenterModel) × W) :
    adjointNormalSliceWithCenter (G := G) I x P W p =
      groupTangentConjugation I (subspaceParameterProduct I P (-p.1.1) : G)
        (x + ((p.1.2 : E) + ((p.2 : DerivedModel) : E))) := rfl

@[simp]
theorem adjointNormalSliceWithCenter_zero (x : E) (P : Submodule ℝ E)
    (W : Submodule ℝ DerivedModel) :
    adjointNormalSliceWithCenter (G := G) I x P W 0 = x := by
  rw [adjointNormalSliceWithCenter, map_zero, adjointNormalSlice_zero]

theorem contDiff_adjointNormalSliceWithCenter (x : E) (P : Submodule ℝ E)
    (W : Submodule ℝ DerivedModel) :
    ContDiff ℝ ∞ (adjointNormalSliceWithCenter (G := G) I x P W) :=
  (contDiff_adjointNormalSlice (G := G) I x P _).comp
    (centerAdjoinedSliceParameters (G := G) I P W).contDiff

/-- The derivative at the origin of the adjoint slice with central
parameters. -/
def adjointNormalSliceWithCenterLinearEquiv {x : E} {P : Submodule ℝ E}
    {W : Submodule ℝ DerivedModel} (hP : IsCompl adModel(x).ker P)
    (hW : IsCompl (LieAlgebra.ad ℝ 𝔰 (derivedPart (K := ℝ) (x : 𝔤))).range W) :
    ((P × CenterModel) × W) ≃L[ℝ] E :=
  (centerAdjoinedSliceParameters (G := G) I P W).trans
    (adjointNormalSliceLinearEquiv (G := G) I hP
      (isCompl_range_ad_centerAdjoinedNormal (L := 𝔤) x hW))

theorem exists_adjointNormalSliceWithCenter_chart (x : E) {P : Submodule ℝ E}
    {W : Submodule ℝ DerivedModel} (hP : IsCompl adModel(x).ker P)
    (hW : IsCompl (LieAlgebra.ad ℝ 𝔰 (derivedPart (K := ℝ) (x : 𝔤))).range W) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, (P × CenterModel) × W) 𝓘(ℝ, E)
        ((P × CenterModel) × W) E ∞,
      0 ∈ e.source ∧ EqOn (adjointNormalSliceWithCenter (G := G) I x P W) e e.source := by
  obtain ⟨e, he0, he⟩ := exists_adjointNormalSlice_chart (G := G) I x hP
    (isCompl_range_ad_centerAdjoinedNormal (L := 𝔤) x hW)
  let T := centerAdjoinedSliceParameters (G := G) I P W
  let e' := T.toDiffeomorph.toPartialDiffeomorph.trans e
  refine ⟨e', ?_, ?_⟩
  · change (0 : (P × CenterModel) × W) ∈ (Set.univ : Set ((P × CenterModel) × W)) ∧
      T 0 ∈ e.source
    exact ⟨mem_univ _, by simpa only [map_zero] using he0⟩
  · intro p hp
    have hp' : T p ∈ e.source := hp.2
    exact he hp'

private theorem mem_rankSet_lieEquiv_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (φ : L ≃ₗ⁅ℝ⁆ L) (x : L) (r : ℕ) :
    φ x ∈ adjointNilpotentRankSet r ↔ x ∈ adjointNilpotentRankSet r := by
  let e := φ.toLinearEquiv
  let A := LieAlgebra.ad ℝ L x
  let B := LieAlgebra.ad ℝ L (φ x)
  have hB : B = e.conjAlgEquiv ℝ A := (LieAlgebra.conj_ad_apply φ x).symm
  have hrange : B.range = A.range.map e.toLinearMap := by
    rw [hB, LinearEquiv.conjAlgEquiv_apply, ← LinearMap.comp_assoc,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective),
      LinearMap.range_comp]
  have hr : finrank ℝ B.range = finrank ℝ A.range :=
    hrange ▸ (Submodule.equivMapOfInjective e.toLinearMap e.injective A.range).symm.finrank_eq
  have hn : IsNilpotent B ↔ IsNilpotent A := hB ▸
    IsNilpotent.map_iff (e.conjAlgEquiv ℝ).injective
  change IsNilpotent B ∧ finrank ℝ B.range ≤ r ↔
    IsNilpotent A ∧ finrank ℝ A.range ≤ r
  rw [hr, hn]

theorem eventually_adjointNormalSliceWithCenter_mem_rankSet_iff {x : 𝔤}
    (d : NilpotentNormalEulerData (derivedPart (K := ℝ) x))
    (hx : IsNilpotent (LieAlgebra.ad ℝ 𝔤 x)) (P : Submodule ℝ E) :
    let W : Submodule ℝ DerivedModel := d.normal
    ∀ᶠ p : (P × CenterModel) × W in 𝓝 0,
      adjointNormalSliceWithCenter (G := G) I x P W p ∈
        adjointNilpotentRankSet (L := 𝔤) (finrank ℝ adModel(x).range) ↔ p.2 = 0 := by
  let W : Submodule ℝ DerivedModel := d.normal
  let : LieAlgebra.IsKilling ℝ 𝔰 := (derivedCenterQuotientEquiv (K := ℝ) (L := 𝔤)).symm.isKilling
  let : IsTopologicalAddGroup (𝔰) := inferInstanceAs (IsTopologicalAddGroup DerivedModel)
  let : ContinuousSMul ℝ (𝔰) := inferInstanceAs (ContinuousSMul ℝ DerivedModel)
  have hV := eventually_eq_zero_of_nilpotent_of_adjointRank_le d
  have hs : Tendsto (Prod.snd : (P × CenterModel) × W → W) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  refine (hs.eventually hV).mono ?_
  intro p hp
  let r := finrank ℝ adModel(x).range
  let a : G := subspaceParameterProduct I P (-p.1.1)
  let v : 𝔤 := centerAdjoinedNormalEquiv (L := 𝔤) W (p.1.2, p.2)
  change groupTangentConjugationLieEquiv I a (x + v) ∈ adjointNilpotentRankSet r ↔ p.2 = 0
  rw [mem_rankSet_lieEquiv_iff]
  change (IsNilpotent (LieAlgebra.ad ℝ 𝔤 (x + v)) ∧
    finrank ℝ (LieAlgebra.ad ℝ 𝔤 (x + v)).range ≤ finrank ℝ adModel(x).range) ↔ p.2 = 0
  rw [isNilpotent_ad_iff_derivedPart, finrank_range_ad_eq_derivedPart (x + v),
    finrank_range_ad_eq_derivedPart x, map_add,
    show derivedPart (K := ℝ) v = (p.2.1 : 𝔰) from
      derivedPart_centerAdjoinedNormalEquiv (L := 𝔤) W p.1.2 p.2]
  constructor
  · intro hm
    exact hp hm.1 hm.2
  · intro h
    rw [h, Submodule.coe_zero, add_zero]
    exact ⟨(isNilpotent_ad_iff_derivedPart x).mp hx, le_rfl⟩

/-- A product neighborhood in the adjoint chart isolates the derived
normal zero section in the bounded nilpotent rank set. -/
theorem exists_nilpotentAdjointSliceWithCenter_chart {x : 𝔤}
    (d : NilpotentNormalEulerData (derivedPart (K := ℝ) x))
    (hx : IsNilpotent (LieAlgebra.ad ℝ 𝔤 x)) {P : Submodule ℝ E}
    (hP : IsCompl adModel(x).ker P) :
    let W : Submodule ℝ DerivedModel := d.normal
    ∃ (e : PartialDiffeomorph 𝓘(ℝ, (P × CenterModel) × W) 𝓘(ℝ, E)
        ((P × CenterModel) × W) E ∞)
      (U : Opens (P × CenterModel)) (V : Opens W),
      0 ∈ U ∧ 0 ∈ V ∧ ((U : Set (P × CenterModel)) ×ˢ (V : Set W)) ⊆ e.source ∧
      EqOn (adjointNormalSliceWithCenter (G := G) I x P W) e e.source ∧
      ∀ p ∈ (U : Set (P × CenterModel)) ×ˢ (V : Set W),
        e p ∈ adjointNilpotentRankSet (L := 𝔤) (finrank ℝ adModel(x).range) ↔ p.2 = 0 := by
  let W : Submodule ℝ DerivedModel := d.normal
  obtain ⟨e, he0, he⟩ := exists_adjointNormalSliceWithCenter_chart (G := G) I x hP (W := W)
    d.isCompl_normal
  have hU := inter_mem (e.open_source.mem_nhds he0)
    (eventually_adjointNormalSliceWithCenter_mem_rankSet_iff (G := G) I d hx P)
  have hprod := (nhds_basis_opens (0 : P × CenterModel)).prod_nhds (nhds_basis_opens (0 : W))
  obtain ⟨⟨U, V⟩, ⟨hU, hV⟩, hUV⟩ := hprod.mem_iff.mp hU
  refine ⟨e, ⟨U, hU.2⟩, ⟨V, hV.2⟩, hU.1, hV.1, fun p hp => (hUV hp).1, he, ?_⟩
  intro p hp
  rw [← he (hUV hp).1]
  exact (hUV hp).2

end Langlands.Geometry.Manifold
