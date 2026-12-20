import Langlands.Endoscopy.SimultaneousTransfer.Stable
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen
import Langlands.Representation.Twist.ContinuousCharacterProof

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

universe u

namespace Auxiliary

section
variable {G C : Type u} [Group G] [Group C] [TopologicalSpace G]
  (i : C →* G) (χ : C →* ℂˣ) (K : OpenSubgroup G)

/-- Extend the inverse character to the union of the translates of a small
open subgroup, by right invariance there and zero elsewhere. -/
def patch (x : G) : ℂ := by
  classical
  exact if h : ∃ c, (i c)⁻¹ * x ∈ K then ((χ h.choose)⁻¹ : ℂˣ).val else 0

variable (small : ∀ c, i c ∈ K → χ c = 1)

include small in
theorem patch_on (c : C) (k : G) (hk : k ∈ K) : patch i χ K (i c * k) = ((χ c)⁻¹ : ℂˣ).val := by
  have h : ∃ d, (i d)⁻¹ * (i c * k) ∈ K := ⟨c, by simpa using hk⟩
  have h' : i (h.choose⁻¹ * c) ∈ K := by
    simpa [mul_assoc] using K.mul_mem h.choose_spec (K.inv_mem hk)
  have e : χ h.choose = χ c := by
    simpa [inv_mul_eq_one] using small _ h'
  rw [patch, dite_eq_left h, e]

theorem patch_off {x : G} (h : ¬∃ c, (i c)⁻¹ * x ∈ K) : patch i χ K x = 0 := by
  rw [patch, dite_eq_right h]

include small in
theorem patch_left (c : C) (x : G) :
    patch i χ K (i c * x) = ((χ c)⁻¹ : ℂˣ).val * patch i χ K x := by
  by_cases h : ∃ d, (i d)⁻¹ * x ∈ K
  · obtain ⟨d, hd⟩ := h
    have e : x = i d * ((i d)⁻¹ * x) := by simp
    conv => lhs; rw [e, ← mul_assoc, ← map_mul, patch_on i χ K small _ _ hd]
    conv => rhs; rw [e, patch_on i χ K small _ _ hd]
    simp [mul_comm]
  · rw [patch_off i χ K h, mul_zero]
    apply patch_off
    rintro ⟨d, hd⟩
    exact h ⟨c⁻¹ * d, by simpa [mul_assoc] using hd⟩

include small in
theorem patch_local [IsTopologicalGroup G] : IsLocallyConstant (patch i χ K) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨(fun k => x * k) '' (K : Set G), isOpenMap_mul_left x _ K.isOpen,
    ⟨1, K.one_mem, mul_one x⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  change patch i χ K (x * k) = patch i χ K x
  by_cases h : ∃ d, (i d)⁻¹ * x ∈ K
  · obtain ⟨d, hd⟩ := h
    have e : x = i d * ((i d)⁻¹ * x) := by simp
    rw [e, mul_assoc, patch_on i χ K small _ _ (K.mul_mem hd hk), patch_on i χ K small _ _ hd]
  · rw [patch_off i χ K h]
    apply patch_off
    rintro ⟨d, hd⟩
    exact h ⟨d, by simpa [mul_assoc] using K.mul_mem hd (K.inv_mem hk)⟩

end
end Auxiliary

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (S : Stable E)

namespace Stable

theorem smallSubgroup : ∃ K : OpenSubgroup (rationalPoints J), IsCompact (K : Set (rationalPoints J)) ∧
    ∀ c, E.includeCenter c ∈ K → S.χ c = 1 := by
  have : IsClosedImmersion E.i.hom.hom.left := E.closed
  have emb : Topology.IsClosedEmbedding E.includeCenter :=
    isClosedEmbedding_rationalPointMap F E.i.hom.hom
  let O := {c | ‖(S.χ c : ℂ) - 1‖ < (1 / 2 : ℝ)}
  have ho : IsOpen O := isOpen_lt (S.continuous.sub continuous_const).norm continuous_const
  obtain ⟨V, hv, he⟩ := emb.isInducing.isOpen_iff.mp ho
  have h1 : 1 ∈ V := by
    have h : 1 ∈ E.includeCenter ⁻¹' V := by rw [he]; simp [O]
    simpa using h
  obtain ⟨K, hK, sub⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (rationalPoints J)).mp (Langlands.BruhatTits.rationalPoint_isLocallyProfinite F J)).2
      V (hv.mem_nhds h1)
  refine ⟨K, hK, fun c hc => Units.ext ?_⟩
  apply complex_eq_one_of_forall_norm_pow_sub_one_lt
  intro n
  have hn : c ^ n ∈ E.includeCenter ⁻¹' V := by
    rw [Set.mem_preimage, map_pow]
    exact sub (K.pow_mem hc n)
  rw [he] at hn
  simpa [O] using hn

/-- A central equivariant test of value one at a given lift, supported over
an arbitrarily small prescribed neighborhood downstairs. -/
theorem bump (p : rationalPoints J) {U : Set (rationalPoints H)} (ho : IsOpen U)
    (hp : E.project p ∈ U) : ∃ f : E.testSpace S.χ, f.val p = 1 ∧
      ∀ y, f.val y ≠ 0 → E.project y ∈ U := by
  obtain ⟨K, _, small⟩ := S.smallSubgroup
  have cp : Continuous E.project := continuous_rationalPointMap F E.π.hom.hom
  have op : IsOpen ((K : Set (rationalPoints J)) ∩ (fun k => E.project (k * p)) ⁻¹' U) :=
    K.isOpen.inter (ho.preimage (cp.comp (continuous_id.mul continuous_const)))
  obtain ⟨L, hL, sub⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (rationalPoints J)).mp (Langlands.BruhatTits.rationalPoint_isLocallyProfinite F J)).2
      _ (op.mem_nhds ⟨K.one_mem, by simpa using hp⟩)
  have sm : ∀ c, E.includeCenter c ∈ L → S.χ c = 1 := fun c h => small c (sub h).1
  let f := Auxiliary.patch E.includeCenter S.χ L
  let proj := fun k => E.project (k * p)
  have support (y) (hy : f (y * p⁻¹) ≠ 0) : E.project y ∈ proj '' (L : Set (rationalPoints J)) := by
    by_cases h : ∃ d, (E.includeCenter d)⁻¹ * (y * p⁻¹) ∈ L
    · obtain ⟨d, hd⟩ := h
      have hz : E.project (E.includeCenter d) = 1 := by
        change E.includeCenter d ∈ E.project.ker
        rw [S.action.kernel]
        exact ⟨d, rfl⟩
      exact ⟨_, hd, by simp [proj, mul_assoc, hz]⟩
    · exact (hy (Auxiliary.patch_off _ _ _ h)).elim
  refine ⟨⟨fun y => f (y * p⁻¹),
    (Auxiliary.patch_local _ _ _ sm).comp_continuous (continuous_id.mul continuous_const),
    fun c y => ?_, _, hL.image (show Continuous proj from cp.comp (continuous_id.mul continuous_const)),
    support⟩, ?_, ?_⟩
  · change f (E.includeCenter c * y * p⁻¹) = _
    rw [mul_assoc]
    exact Auxiliary.patch_left _ _ _ sm c _
  · simpa [f] using Auxiliary.patch_on E.includeCenter S.χ L sm 1 1 L.one_mem
  · intro y hy
    obtain ⟨k, hk, h⟩ := support y hy
    exact h ▸ (show proj k ∈ U from (sub hk).2)

end Stable
end Langlands.Endoscopy.SimultaneousTransfer
