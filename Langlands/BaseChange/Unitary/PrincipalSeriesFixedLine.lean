import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalVector
import Langlands.BaseChange.Unitary.PrincipalSeriesLeviRestriction
import Langlands.Representation.Category.ConstituentDichotomy
import Langlands.Representation.Category.SubquotientLengthTwo
import Langlands.Representation.CuspidalSupport.QuasicuspidalEmbeddingProof
import Langlands.Representation.Jacquet.IrreducibleFixedVectorGeneration
import Langlands.Representation.Smooth.FixedVectors.LawsProof
import Langlands.Representation.Compact.SurjectivityProof

/-! # The constituent detected by a compact open fixed line

See `PrincipalSeriesFixedLine.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open _root_.CategoryTheory SmoothRep

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A D : SmoothRep.{0,u,v} ℂ G} (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

/-- The subrepresentation spanned by the translates of a compact open fixed space. -/
def sphericalSpan (A : SmoothRep.{0,u,v} ℂ G) : Subrepresentation A.representation where
  toSubmodule := Submodule.span ℂ {x | ∃ (g : G) (v : fixedVectors A.representation K.toSubgroup),
    A.representation g v.val = x}
  apply_mem_toSubmodule := by
    intro g x hx
    apply Submodule.span_induction (p := fun y _ => A.representation g y ∈
      Submodule.span ℂ {z | ∃ (h : G) (v : fixedVectors A.representation K.toSubgroup),
        A.representation h v.val = z}) _ _ _ _ hx
    · rintro _ ⟨h, v, rfl⟩
      exact Submodule.subset_span ⟨g * h, v, by rw [map_mul, Module.End.mul_apply]⟩
    · rw [map_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro r a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ r ha

theorem fixed_mem_sphericalSpan (v : fixedVectors A.representation K.toSubgroup) :
    v.val ∈ sphericalSpan K A :=
  Submodule.subset_span (s := {x | ∃ (g : G) (w : fixedVectors A.representation K.toSubgroup),
    A.representation g w.val = x}) ⟨1, v, by simp⟩

variable (hA : Module.finrank ℂ (fixedVectors A.representation K.toSubgroup) = 1)

include hA in
theorem fixed_eq_smul {v : A} (hv : v ∈ fixedVectors A.representation K.toSubgroup) (hn : v ≠ 0)
    (w : fixedVectors A.representation K.toSubgroup) : ∃ c : ℂ, c • v = w.val := by
  have hne : (⟨v, hv⟩ : fixedVectors A.representation K.toSubgroup) ≠ 0 :=
    fun h => hn (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hA w
  exact ⟨c, congrArg Subtype.val hc⟩

include hA in
theorem sphericalSpan_generated (v : fixedVectors A.representation K.toSubgroup) (hv : v ≠ 0)
    (N : Subrepresentation (subrepresentation A (sphericalSpan K A)).representation)
    (hn : (⟨v.val, fixed_mem_sphericalSpan K v⟩ : sphericalSpan K A) ∈ N) : N = ⊤ := by
  let S := sphericalSpan K A
  have hle : S.toSubmodule ≤ N.toSubmodule.map S.toSubmodule.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, w, rfl⟩
    obtain ⟨c, hc⟩ := fixed_eq_smul K hA v.property (fun h => hv (Subtype.ext h)) w
    rw [← hc, map_smul]
    apply Submodule.smul_mem
    exact ⟨_, N.apply_mem_toSubmodule g hn, rfl⟩
  apply SetLike.ext
  intro x
  refine ⟨fun _ => Submodule.mem_top, fun _ => ?_⟩
  obtain ⟨y, hy, he⟩ := hle x.property
  exact (show y = x from Subtype.ext he) ▸ hy

section Exact

variable [IsTopologicalGroup G]

include hK in
theorem isSubquotient_of_fixed_in_subrepresentation (hD : D.IsIrreducible)
    (h : D.IsSubquotient A) (hf : Nontrivial (fixedVectors D.representation K.toSubgroup))
    (S : Subrepresentation A.representation) (hs : fixedVectors A.representation K.toSubgroup ≤
      S.toSubmodule) : D.IsSubquotient (subrepresentation A S) := by
  rcases irreducibleSubquotient_dichotomy hD h S with h | h
  · exact h
  have := nontrivial_fixedVectors_of_isSubquotient K hK h hf
  obtain ⟨w, hw⟩ := exists_ne (0 : fixedVectors (quotient A S).representation K.toSubgroup)
  obtain ⟨v, rfl⟩ := Compact.fixedVectorSurjectivity G A (quotient A S) _ _ A.isSmooth
    (quotient A S).isSmooth K hK (hom (mkQ A S)) (mkQ_surjective A S) w
  exact False.elim (hw (Subtype.ext ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr
    (hs v.property))))

include hK hA in
theorem exists_unique_spherical_subquotient :
    ∃ V : SmoothRep.{0,u,v} ℂ G, V.IsIrreducible ∧ V.IsSubquotient A ∧
      Module.finrank ℂ (fixedVectors V.representation K.toSubgroup) = 1 ∧
      V.IsQuotient (subrepresentation A (sphericalSpan K A)) ∧
      ∀ D : SmoothRep.{0,u,v} ℂ G, D.IsIrreducible → D.IsSubquotient A →
        Nontrivial (fixedVectors D.representation K.toSubgroup) → Nonempty (D ≅ V) := by
  classical
  let S := sphericalSpan K A
  let W := subrepresentation A S
  have : Nontrivial (fixedVectors A.representation K.toSubgroup) :=
    Module.nontrivial_of_finrank_eq_succ hA
  obtain ⟨v, hv⟩ := exists_ne (0 : fixedVectors A.representation K.toSubgroup)
  let w : W := ⟨v.val, fixed_mem_sphericalSpan K v⟩
  have hw : w ≠ 0 := fun h => hv (Subtype.ext (congrArg S.toSubmodule.subtype h))
  have : Nontrivial W := ⟨w, 0, hw⟩
  obtain ⟨N, hN⟩ := CuspidalSupport.QuasicuspidalEmbedding.exists_isCoatom_subrepresentation
    W.representation {w} (fun N h => sphericalSpan_generated K hA v hv N (h w (by simp)))
  have hn : w ∉ N := fun h => hN.1 (sphericalSpan_generated K hA v hv N h)
  let V := quotient W N
  let q := hom (mkQ W N)
  have hker : ∀ x, q x = 0 ↔ x ∈ N := fun x => Submodule.Quotient.mk_eq_zero _
  have hi : V.IsIrreducible := CuspidalSupport.QuasicuspidalEmbedding.isIrreducible_of_isCoatom
    q (mkQ_surjective W N) N hN hker
  have hwf : w ∈ fixedVectors W.representation K.toSubgroup := fun k => Subtype.ext (v.property k)
  have hspan (z : fixedVectors W.representation K.toSubgroup) : ∃ c : ℂ, c • w = z.val := by
    obtain ⟨c, hc⟩ := fixed_eq_smul K hA v.property (fun h => hv (Subtype.ext h))
      (fixedVectorsMap (hom (subtype A S)) K.toSubgroup z)
    exact ⟨c, Subtype.ext hc⟩
  refine ⟨V, hi, ⟨S, N, ⟨Iso.refl _⟩⟩, ?_, quotient_isQuotient N, ?_⟩
  · let a : fixedVectors V.representation K.toSubgroup := ⟨q w, map_mem_fixedVectors q hwf⟩
    have ha : a ≠ 0 := fun h => hn ((hker w).mp (congrArg Subtype.val h))
    apply (finrank_eq_one_iff_of_nonzero' a ha).mpr
    intro b
    obtain ⟨z, rfl⟩ := Compact.fixedVectorSurjectivity G W V _ _ W.isSmooth V.isSmooth K hK q
      (mkQ_surjective W N) b
    obtain ⟨c, hc⟩ := hspan z
    refine ⟨c, Subtype.ext ?_⟩
    change c • q w = q z.val
    rw [← hc, map_smul]
  · intro D hD hDA hf
    have hd := isSubquotient_of_fixed_in_subrepresentation K hK hD hDA hf S
      (fun x hx => fixed_mem_sphericalSpan K ⟨x, hx⟩)
    rcases irreducibleSubquotient_dichotomy hD hd N with h | h
    · have := nontrivial_fixedVectors_of_isSubquotient K hK h hf
      obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors (subrepresentation W N).representation K.toSubgroup)
      obtain ⟨c, hc⟩ := hspan (fixedVectorsMap (hom (subtype W N)) K.toSubgroup x)
      change c • w = x.val.val at hc
      have hc0 : c ≠ 0 := by
        intro hz
        rw [hz, zero_smul] at hc
        exact hx (Subtype.ext (Subtype.ext hc.symm))
      apply False.elim ∘ hn
      rw [← inv_smul_smul₀ hc0 w, hc]
      exact N.toSubmodule.smul_mem _ x.val.property
    · exact nonempty_iso_of_isSubquotient_of_isIrreducible hi hD h

end Exact

namespace BorelData.IsIwasawa

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {B : BorelData G} (hB : B.IsIwasawa)

include hB in
theorem finrank_fixedVectors_principalSeries (χ : B.UnramifiedCharacter) :
    Module.finrank ℂ (fixedVectors (B.principalSeries χ).representation B.level.subgroup) = 1 := by
  obtain ⟨hf, he⟩ := hB.isStandardSphericalVector_sphericalVector χ
  let v : fixedVectors (B.principalSeries χ).representation B.level.subgroup :=
    ⟨hB.sphericalVector χ, hf⟩
  have hv : v ≠ 0 := by
    intro h
    have hz : B.eval χ (hB.sphericalVector χ) 1 = 0 :=
      congrArg (fun w => B.eval χ w.val 1) h
    exact one_ne_zero (he.symm.trans hz)
  apply (finrank_eq_one_iff_of_nonzero' v hv).mpr
  intro w
  let c := B.eval χ w.val 1
  refine ⟨c, Subtype.ext (sub_eq_zero.mp ?_)⟩
  by_contra hn
  apply B.eval_one_ne_zero_of_mem_fixedVectors hB.exists_mul_mem
    (Submodule.sub_mem _ (Submodule.smul_mem _ c hf) w.property) hn
  change c * B.eval χ (hB.sphericalVector χ) 1 - c = 0
  rw [he, mul_one, sub_self]

include hB in
theorem exists_unique_sphericalConstituent (χ : B.UnramifiedCharacter) :
    ∃ V : SmoothRep.{0,u,u} ℂ G, B.IsSphericalConstituent χ V ∧
      V.IsQuotient (subrepresentation (B.principalSeries χ)
        (sphericalSpan B.level.openSubgroup (B.principalSeries χ))) ∧
      ∀ D, B.IsSphericalConstituent χ D → Nonempty (D ≅ V) := by
  obtain ⟨V, hi, hs, hf, hq, hu⟩ := exists_unique_spherical_subquotient B.level.openSubgroup
    B.level.isCompact (hB.finrank_fixedVectors_principalSeries χ)
  exact ⟨V, ⟨hi, hs, hf⟩, hq, fun D hD => hu D hD.1 hD.2.1
    (Module.nontrivial_of_finrank_eq_succ hD.2.2)⟩

end BorelData.IsIwasawa

end Langlands.BaseChange.Unitary.PrincipalSeries
