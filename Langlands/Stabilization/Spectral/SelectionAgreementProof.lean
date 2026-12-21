import Langlands.Stabilization.Spectral.SelectionAgreement
import Langlands.Shimura.LevelHeckeBasis

/-! # Agreement of the outside Hecke algebra action with adelic selection -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete

section Hecke

variable {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem sum_one_coset (ρ : Representation ℂ G H) {D : Subgroup G}
    {s : Finset G} {x : G} (h : ∃! y, y ∈ s ∧ y⁻¹ * x ∈ D)
    {v : H} (hv : ∀ k ∈ D, ρ k v = v) [DecidablePred (· ∈ D)] :
    (∑ y ∈ s, if y⁻¹ * x ∈ D then ρ y v else 0) = ρ x v := by
  obtain ⟨y, ⟨hy, hyx⟩, hu⟩ := h
  rw [Finset.sum_eq_single_of_mem y hy, ite_eq_left hyx]
  · have he := congrArg (ρ y) (hv _ hyx)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at he
    exact he.symm
  · intro z hz hzy
    exact ite_eq_right (fun hz' => hzy (hu z ⟨hz, hz'⟩))

/-- The sum on a fixed vector is independent of the transversal. -/
theorem sum_transversal_eq (ρ : Representation ℂ G H) {D : Subgroup G}
    {g : G} {s t : Finset G} (hs : IsDoubleCosetTransversal D g s)
    (ht : IsDoubleCosetTransversal D g t) {v : H} (hv : ∀ k ∈ D, ρ k v = v) :
    ∑ x ∈ s, ρ x v = ∑ y ∈ t, ρ y v := by
  classical
  have sum_row (r u : Finset G) (hr : IsDoubleCosetTransversal D g r)
      (hu : IsDoubleCosetTransversal D g u) :
      ∑ x ∈ r, ρ x v = ∑ x ∈ r, ∑ y ∈ u, if y⁻¹ * x ∈ D then ρ y v else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hr.1 _ hx
    exact (sum_one_coset ρ (hu.2 a ha b hb) hv).symm
  rw [sum_row s t hs ht, sum_row t s ht hs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have hi : x⁻¹ * y ∈ D ↔ y⁻¹ * x ∈ D := by rw [← D.inv_mem_iff, mul_inv_rev, inv_inv]
  rw [hi]
  split_ifs with h
  · have he := congrArg (ρ y) (hv _ h)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at he
    exact he.symm
  · rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Subgroup G) (K : CompactOpenLevel A) (g : A)

/-- The image in the ambient group of the representatives used by the level operator. -/
private def rep (q : HeckeCosets K K g) : G := (((q.out : A) * g : A) : G)

private theorem rep_rel (q p : HeckeCosets K K g) :
    (rep A K g q)⁻¹ * rep A K g p ∈ K.subgroup.map A.subtype ↔ q = p := by
  have hc (i : HeckeCosets K K g) :
      cosetPoint K K g i = (((i.out : A) * g : A) : A ⧸ K.subgroup) := by
    exact (congrArg (cosetPoint K K g) (QuotientGroup.out_eq' i)).symm
  rw [← (cosetPoint_injective K K g).eq_iff, hc q, hc p, QuotientGroup.eq]
  change A.subtype (((q.out : A) * g)⁻¹ * ((p.out : A) * g)) ∈ K.subgroup.map A.subtype ↔ _
  exact Subgroup.mem_map_iff_mem A.subtype_injective

private theorem rep_injective : Function.Injective (rep A K g) := by
  intro q p he
  apply (rep_rel A K g q p).mp
  rw [he, inv_mul_cancel]
  exact Subgroup.one_mem _

open Classical in
private theorem rep_transversal :
    IsDoubleCosetTransversal (K.subgroup.map A.subtype) g
      (Finset.univ.image (rep A K g)) := by
  constructor
  · intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨_, ⟨_, q.out.property, rfl⟩, 1, Subgroup.one_mem _, ?_⟩
    rw [mul_one]
    rfl
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
    let q : HeckeCosets K K g := (⟨k, hk⟩ : K.subgroup)
    have hq : (rep A K g q)⁻¹ * (A.subtype k * (g : G) * A.subtype l) ∈
        K.subgroup.map A.subtype := by
      have he : cosetPoint K K g q = (((q.out : A) * g : A) : A ⧸ K.subgroup) :=
        (congrArg (cosetPoint K K g) (QuotientGroup.out_eq' q)).symm
      have hm : ((q.out : A) * g)⁻¹ * (k * g) ∈ K.subgroup := QuotientGroup.eq.mp he.symm
      rw [← mul_assoc]
      exact Subgroup.mul_mem _ (Subgroup.mem_map_of_mem A.subtype hm)
        (Subgroup.mem_map_of_mem A.subtype hl)
    refine ⟨rep A K g q, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), hq⟩, ?_⟩
    rintro x ⟨hx, hx'⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    apply congrArg (rep A K g)
    apply (rep_rel A K g p q).mp
    simpa only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right] using
      (K.subgroup.map A.subtype).mul_mem hx' ((K.subgroup.map A.subtype).inv_mem hq)

/-- The finite adelic sums and the full fixed-vector action impose the same
character condition, without a smoothness assumption on the representation. -/
theorem hasSphericalCharacter_iff_away (ρ : Representation ℂ G H)
    (χ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ) (W : Submodule ℂ H) :
    HasSphericalCharacter ρ (K.subgroup.map A.subtype) A (awayHeckeValue A K χ) W ↔
      HasAwayHeckeCharacter ρ A K χ W := by
  classical
  constructor
  · intro h v hv a
    have ha : a ∈ Submodule.span ℂ (Set.range fun g : A =>
        (doubleCoset K g : LevelHeckeAlgebra ℂ K.subgroup)) := by
      rw [span_doubleCoset]
      exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, rfl⟩ := ha
      have hfix : ∀ k ∈ K.subgroup.map A.subtype, ρ k v = v := by
        rintro _ ⟨k, hk, rfl⟩
        exact v.property ⟨k, hk⟩
      have he := h x x.2 _ (rep_transversal A K x) _ hv hfix
      rw [Finset.sum_image (rep_injective A K x).injOn, awayHeckeValue, dite_eq_left x.2] at he
      apply Subtype.ext
      rw [doubleCoset_smul, heckeOperator_apply_out]
      exact he
    | zero => simp
    | add a b _ _ ha hb => rw [add_smul, ha, hb, map_add, add_smul]
    | smul r a _ ha => rw [smul_assoc, ha, map_smul, smul_assoc]
  · intro h x hx s hs v hv hfix
    let y : A := ⟨x, hx⟩
    let w : fixedVectors (ρ.comp A.subtype) K.subgroup :=
      ⟨v, fun k => hfix _ (Subgroup.mem_map_of_mem A.subtype k.property)⟩
    have he := congrArg Subtype.val (h w hv (doubleCoset K y))
    rw [doubleCoset_smul, heckeOperator_apply_out] at he
    rw [sum_transversal_eq ρ hs (rep_transversal A K y) hfix,
      Finset.sum_image (rep_injective A K y).injOn, awayHeckeValue, dite_eq_left hx]
    exact he

end Hecke

open Langlands.Global
open scoped _root_.CategoryTheory.MonObj Manifold ContDiff

/-- Selection by the isotypic parts of irreducible subrepresentations with
level invariants and the specified infinitesimal and full Hecke characters. -/
theorem selectionAgreement : SelectionAgreementStatement := by
  intro F _ _ G _ _ hG d hsmooth ν L V K hK χ E
  dsimp only
  rw [mem_levelSelectedParts_iff_fixed hG hsmooth ν L V _ E]
  apply exists_congr
  intro W
  simp only [IsSelectedByInvariants, ← hK, hasSphericalCharacter_iff_away, and_assoc]

end Langlands.Stabilization.Spectral
