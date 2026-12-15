import Langlands.BaseChange.Unitary.PrincipalSeriesFixedLine
import Langlands.Representation.Smooth.Admissibility.ExactProof

/-! # Induction on the dimension of a compact open fixed space -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open SmoothRep BaseChange.Unitary.PrincipalSeries CuspidalSupport.QuasicuspidalEmbedding

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (hc : ∀ H : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ H)
  (A : SmoothRep.{0,u,v} ℂ G)

/-- The dimension at a fixed compact open level. -/
def kpLevelDimension : ℕ := Module.finrank ℂ (fixedVectors A.representation K.toSubgroup)

include hc in
theorem kpLevel_admissible (hA : A.IsAdmissible) (S : Subrepresentation A.representation) :
    (A.subrepresentation S).IsAdmissible ∧ (A.quotient S).IsAdmissible := by
  have he : LinearMap.range (hom (A.subtype S)).toLinearMap =
      LinearMap.ker (hom (A.mkQ S)).toLinearMap := by
    change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  exact (isAdmissible_iff_of_shortExact hc _ _ (A.subtype_injective S)
    (A.mkQ_surjective S) he A.isSmooth).mp hA

include hK in
theorem kpLevelDimension_add (hA : A.IsAdmissible) (S : Subrepresentation A.representation) :
    kpLevelDimension K A = kpLevelDimension K (A.subrepresentation S) +
      kpLevelDimension K (A.quotient S) := by
  let i := hom (A.subtype S)
  let q := hom (A.mkQ S)
  let f := Compact.fixedVectorMap _ _ i K.toSubgroup
  let g := Compact.fixedVectorMap _ _ q K.toSubgroup
  have hi : Function.Injective f := by
    intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext (A.subtype_injective S he)
  have hq : Function.Surjective g := Compact.fixedVectorSurjectivity G A (A.quotient S)
    _ _ A.isSmooth (A.quotient S).isSmooth K hK q (A.mkQ_surjective S)
  have he : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap := by
    change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  have hfg : LinearMap.range f = LinearMap.ker g := by
    ext x
    exact (fixedVectorMap_exact i q (A.subtype_injective S) he K.toSubgroup x).symm
  let := hA.2 K
  unfold kpLevelDimension
  rw [← LinearMap.finrank_range_add_finrank_ker g, LinearMap.range_eq_top.mpr hq,
    finrank_top, ← hfg, LinearMap.finrank_range_of_inj hi, add_comm]

omit [IsTopologicalGroup G] in
private theorem span_top (N : Subrepresentation (A.subrepresentation (sphericalSpan K A)).representation)
    (hj : ∀ w : fixedVectors A.representation K.toSubgroup,
      (⟨w.val, fixed_mem_sphericalSpan K w⟩ : sphericalSpan K A) ∈ N) : N = ⊤ := by
  let S := sphericalSpan K A
  have hle : S.toSubmodule ≤ N.toSubmodule.map S.toSubmodule.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, w, rfl⟩
    exact ⟨_, N.apply_mem_toSubmodule g (hj w), rfl⟩
  apply SetLike.ext
  intro x
  refine ⟨fun _ => Submodule.mem_top, fun _ => ?_⟩
  obtain ⟨y, hy, he⟩ := hle x.property
  exact (show y = x from Subtype.ext he) ▸ hy

omit [IsTopologicalGroup G] in
private theorem span_generates (hA : A.IsAdmissible) :
    ∃ s : Finset (sphericalSpan K A),
      ∀ N : Subrepresentation (A.subrepresentation (sphericalSpan K A)).representation,
        (∀ x ∈ s, x ∈ N) → N = ⊤ := by
  classical
  let W := fixedVectors A.representation K.toSubgroup
  let S := sphericalSpan K A
  let j : W →ₗ[ℂ] S.toSubmodule := W.subtype.codRestrict _ (fun x => fixed_mem_sphericalSpan K x)
  let := hA.2 K
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := W)
  refine ⟨s.image j, fun N hN => ?_⟩
  have hj : ∀ w : W, j w ∈ N.toSubmodule := by
    have hl : Submodule.span ℂ (s : Set W) ≤ N.toSubmodule.comap j :=
      Submodule.span_le.mpr fun w hw => hN _ (Finset.mem_image_of_mem j hw)
    rw [hs] at hl
    exact fun w => hl Submodule.mem_top
  exact span_top K A N hj

include hK hc in
set_option maxHeartbeats 800000 in
/-- An extension-closed property follows from the irreducible case and the case
with no fixed vectors at the chosen level. -/
theorem kpFixedLevelInduction (P : SmoothRep.{0,u,v} ℂ G → Prop)
    (hzero : ∀ A, A.IsAdmissible → kpLevelDimension K A = 0 → P A)
    (hirr : ∀ A, A.IsAdmissible → A.IsIrreducible → P A)
    (hext : ∀ A, A.IsAdmissible → ∀ S : Subrepresentation A.representation,
      P (A.subrepresentation S) → P (A.quotient S) → P A) (hA : A.IsAdmissible) : P A := by
  classical
  induction hn : kpLevelDimension K A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hz : kpLevelDimension K A = 0
    · exact hzero A hA hz
    let S := sphericalSpan K A
    let W := A.subrepresentation S
    obtain ⟨hW, hQ⟩ := kpLevel_admissible hc A hA S
    have hQzero : kpLevelDimension K (A.quotient S) = 0 := by
      have : Subsingleton (fixedVectors (A.quotient S).representation K.toSubgroup) := by
        apply subsingleton_of_forall_eq 0
        intro w
        obtain ⟨v, rfl⟩ := Compact.fixedVectorSurjectivity G A (A.quotient S) _ _ A.isSmooth
          (A.quotient S).isSmooth K hK (hom (A.mkQ S)) (A.mkQ_surjective S) w
        exact Subtype.ext ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr
          (fixed_mem_sphericalSpan K v))
      exact Module.finrank_zero_of_subsingleton
    apply hext A hA S _ (hzero _ hQ hQzero)
    have he : kpLevelDimension K A = kpLevelDimension K W := by
      rw [kpLevelDimension_add K hK A hA S, hQzero, add_zero]
    have : Nontrivial W := by
      by_contra! h
      apply hz
      rw [he]
      exact Module.finrank_zero_of_subsingleton
    obtain ⟨s, hs⟩ := span_generates K A hA
    obtain ⟨N, hN⟩ := exists_isCoatom_subrepresentation W.representation s hs
    let q := hom (W.mkQ N)
    have hker : ∀ x, q x = 0 ↔ x ∈ N := fun x => Submodule.Quotient.mk_eq_zero _
    have hi : (W.quotient N).IsIrreducible :=
      isIrreducible_of_isCoatom q (W.mkQ_surjective N) N hN hker
    obtain ⟨hU, hD⟩ := kpLevel_admissible hc W hW N
    apply hext W hW N _ (hirr _ hD hi)
    have hpos : 0 < kpLevelDimension K (W.quotient N) := by
      have hex : ∃ v : fixedVectors A.representation K.toSubgroup,
          (⟨v.val, fixed_mem_sphericalSpan K v⟩ : W) ∉ N := by
        by_contra! hall
        exact hN.1 (span_top K A N hall)
      obtain ⟨v, hv⟩ := hex
      let w : W := ⟨v.val, fixed_mem_sphericalSpan K v⟩
      have hw : w ∈ fixedVectors W.representation K.toSubgroup := fun k => Subtype.ext (v.property k)
      let b := Compact.fixedVectorMap _ _ q K.toSubgroup ⟨w, hw⟩
      have hb : b ≠ 0 := fun h => hv ((hker w).mp (congrArg Subtype.val h))
      let := hD.2 K
      let : Nontrivial (fixedVectors (W.quotient N).representation K.toSubgroup) := ⟨b, 0, hb⟩
      exact Module.finrank_pos
    rw [he, kpLevelDimension_add K hK W hW N] at hn
    exact ih _ (by omega : kpLevelDimension K (W.subrepresentation N) < n) _ hU rfl

end Langlands.KazhdanPatterson
