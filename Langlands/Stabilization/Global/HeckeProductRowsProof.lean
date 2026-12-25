import Langlands.Stabilization.Global.HeckeProductRows

/-! # Proof of the product orbit equations and the regrouping over localization fibres -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj ComplexOrder
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

namespace LocalFamily.Expansion.Rows

/-- Under local triangularity the entry of a representation index at its own
leading orbit is positive: every nonzero summand there is positive and the
diagonal summand is present. -/
theorem entry_leading_pos {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
    (R : LocalFamily.Expansion.Rows.{i,r,y,k,z} P) (hR : R.Triangular) (l : P.I) :
    0 < R.entry (R.leading l) l := by
  unfold LocalFamily.Expansion.Rows.entry
  apply Finset.sum_pos'
  · intro j hj
    split_ifs with ho
    · by_cases hn : R.n l j = 0
      · simp [hn]
      · have hpos : 0 < R.n l j := ((hR l j hj hn).2 (by rw [ho])).2 (by rw [ho])
        exact (mul_pos hpos (Complex.zero_lt_real.mpr (R.positive j))).le
    · exact le_rfl
  · refine ⟨R.head l, (R.diagonal l).1, ?_⟩
    rw [ite_eq_left (show R.orbit (R.head l) = R.leading l from rfl)]
    have hpos : 0 < R.n l (R.head l) :=
      ((hR l (R.head l) (R.diagonal l).1 (R.diagonal l).2).2 rfl).2 rfl
    exact mul_pos hpos (Complex.zero_lt_real.mpr (R.positive _))

end LocalFamily.Expansion.Rows

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a} {E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A}

/-- A sum over the active indices of terms `c_l φ(label l)` regroups over the
fibres of the localization into the sum of `c_S(d) φ(d)`. -/
theorem hasSum_fibres
    (K : FamilySystem.PositiveExpansion.Localization.{u,i,r,j,p,w,t,y,k,z} E)
    (φ : K.Label → ℂ) {s : ℂ}
    (h : HasSum (fun l : K.active => (E.c l.val : ℂ) * φ (K.label l)) s) :
    HasSum (fun d => (K.coefficient d : ℂ) * φ d) s := by
  convert h.tsum_fiberwise K.label using 1
  funext d
  have h2 : ∑' b : K.label ⁻¹' {d}, (E.c b.val.val : ℂ) * φ (K.label b.val)
      = ∑' b : K.label ⁻¹' {d}, (E.c b.val.val : ℂ) * φ d := by
    congr 1
    funext b
    rw [show K.label b.val = d from b.property]
  rw [h2, tsum_mul_right, ← Complex.ofReal_tsum,
    tsum_subtype (K.label ⁻¹' {d}) (fun l : K.active => E.c l.val)]
  congr 2
  unfold coefficient
  congr 1
  funext l
  simp [Set.indicator_apply]

end FamilySystem.PositiveExpansion.Localization

open FamilySystem.PositiveExpansion FamilySystem.PositiveExpansion.Localization in
/-- Unique assembly of local families, finite support and global realization of
the weighted product orbit rows, the orbit equations, and under local
triangularity the regrouping over the localization fibres. -/
theorem heckeProductRows : HeckeProductRowsStatement.{u,i,r,k,z,j,p,w,t,y} := by
  intro hP hF hL F _ _ G _ W _ _ D L a A E K hB hfin hK
  -- Unique assembly: the common local source is the image of a local source.
  have families : ∀ X : K.Tests, ∃! Y, K.assemble X Y := by
    intro X
    refine (hF hP).2 K.B hK.factors _ fun v => ?_
    obtain ⟨f, hf⟩ := (X v).property
    exact ⟨K.source v f, fun e => by rw [hK.transfer, hf, hK.stable]⟩
  -- For a tuple of orbits, a finite set of possible weighted support and simultaneous
  -- realization of the unweighted entries on any finite list of active indices.
  have key : ∀ o : K.Orbit, ∃ T₀ : Finset E.I, ∀ T : Finset K.active, ∃ X Y, K.assemble X Y ∧
      (∀ l ∉ T₀, E.term l Y = 0) ∧ ∀ l ∈ T, E.character l.val Y = K.entry o (K.label l) := by
    intro o
    choose b hb using fun v =>
      (hL (K.P v) (K.R v) (hK.interpolation v) (hK.sections v) (hK.expansion v)).1 (o v)
    obtain ⟨c, hc⟩ := hK.bounds b
    obtain ⟨T₀, hT₀⟩ := hB c
    refine ⟨T₀, fun T => ?_⟩
    choose X hXb hXe using fun v => hb v (T.image fun l => K.label l v)
    obtain ⟨Y, hY, -⟩ := families X
    refine ⟨X, Y, hY, fun l hl => hT₀ Y (hc X Y hY hXb) l hl, fun l hl => ?_⟩
    rw [hK.tensor X Y hY l, Localization.character, Localization.entry]
    exact Finset.prod_congr rfl fun v _ => hXe v _ (Finset.mem_image_of_mem _ hl)
  -- Finite support and realization of the weighted rows.
  have main : ∀ o : K.Orbit,
      (Function.support (K.contribution o)).Finite ∧ ∀ T, ∃ Y, K.Realizes o T Y := by
    intro o
    obtain ⟨T₀, hT₀⟩ := key o
    have off : ∀ l ∉ T₀, K.contribution o l = 0 := by
      intro l hl
      unfold contribution
      split_ifs with h
      · obtain ⟨X, Y, -, hz, he⟩ := hT₀ {⟨l, h⟩}
        have hzl := hz l hl
        rw [FamilySystem.PositiveExpansion.term, he ⟨l, h⟩ (Finset.mem_singleton_self _)] at hzl
        exact hzl
      · rfl
    refine ⟨T₀.finite_toSet.subset fun l hl => ?_, fun T => ?_⟩
    · by_contra h
      exact hl (off l h)
    · obtain ⟨X, Y, hY, hz, he⟩ := hT₀ (T ∪ T₀.subtype (· ∈ K.active))
      refine ⟨Y, ⟨X, hY⟩, fun l => ?_, fun l hl => he l (Finset.mem_union_left _ hl)⟩
      by_cases hlT : l ∈ T₀
      · unfold contribution
        split_ifs with h
        · rw [FamilySystem.PositiveExpansion.term,
            he ⟨l, h⟩ (Finset.mem_union_right _ (Finset.mem_subtype.mpr hlT))]
        · rw [FamilySystem.PositiveExpansion.term, hK.ramified X Y hY l h, mul_zero]
      · rw [hz l hlT, off l hlT]
  have rows : K.ProductRows := by
    refine ⟨families, fun o => (main o).1, fun o T => (main o).2 T, fun h0 o => ?_⟩
    obtain ⟨Y, -, hY, -⟩ := (main o).2 ∅
    exact (tsum_congr fun l => (hY l).symm).trans (h0 Y)
  refine ⟨rows, fun htri => ?_⟩
  -- The product entry of a label tuple at its leading orbits is nonzero.
  have lead : ∀ d : K.Label, K.entry (K.leading d) d ≠ 0 := by
    intro d
    rw [Localization.entry, Finset.prod_ne_zero_iff]
    intro v _
    exact ((K.R v).entry_leading_pos (htri v) (d v)).ne'
  have fibre : ∀ d : K.Label, {l : K.active | K.label l = d ∧ E.c l.val ≠ 0}.Finite := by
    intro d
    refine ((main (K.leading d)).1.preimage
      (fun _ _ _ _ h => Subtype.val_injective h)).subset ?_
    rintro l ⟨hl, hc⟩
    show K.contribution (K.leading d) l.val ≠ 0
    rw [contribution, dite_eq_left l.property]
    show (E.c l.val : ℂ) * K.entry (K.leading d) (K.label l) ≠ 0
    rw [hl]
    exact mul_ne_zero (by exact_mod_cast hc) (lead d)
  have nonneg : ∀ d, 0 ≤ K.coefficient d := fun d => tsum_nonneg fun l => by
    split_ifs
    · exact E.nonneg _
    · exact le_rfl
  have zero : ∀ d, K.coefficient d = 0 ↔ ∀ l : K.active, K.label l = d → E.c l.val = 0 := by
    intro d
    have hs : Summable (fun l : K.active => if K.label l = d then E.c l.val else 0) := by
      refine summable_of_hasFiniteSupport ((fibre d).subset ?_)
      intro l hl
      by_cases h : K.label l = d
      · refine ⟨h, fun hc => hl ?_⟩
        simp [h, hc]
      · exact absurd (by simp [h]) hl
    have hnn : ∀ l : K.active, 0 ≤ (if K.label l = d then E.c l.val else 0) := fun l => by
      split_ifs
      · exact E.nonneg _
      · exact le_rfl
    rw [coefficient, ← hs.hasSum_iff, hasSum_zero_iff_of_nonneg hnn]
    constructor
    · intro h l hl
      simpa [hl] using congrFun h l
    · intro h
      funext l
      split_ifs with hl
      · exact h l hl
      · rfl
  refine ⟨fibre, nonneg, zero, fun X Y hY => ?_, fun o => ?_⟩
  · apply hasSum_fibres K (fun d => K.character d X)
    have hsum : HasSum (fun l => E.term l Y) (∑' l, E.term l Y) :=
      (summable_of_hasFiniteSupport (hfin Y)).hasSum
    have hsupp : Function.support (fun l => E.term l Y) ⊆ K.active := by
      intro l hl
      by_contra h
      apply hl
      simp only [FamilySystem.PositiveExpansion.term, hK.ramified X Y hY l h, mul_zero]
    convert (hasSum_subtype_iff_of_support_subset hsupp).mpr hsum using 1
    funext l
    simp only [Function.comp_apply, FamilySystem.PositiveExpansion.term, hK.tensor X Y hY l]
  · apply hasSum_fibres K (fun d => K.entry o d)
    have hsum : HasSum (K.contribution o) (∑' l, K.contribution o l) :=
      (summable_of_hasFiniteSupport (main o).1).hasSum
    have hsupp : Function.support (K.contribution o) ⊆ K.active := by
      intro l hl
      by_contra h
      apply hl
      simp only [contribution, dite_eq_right h]
    convert (hasSum_subtype_iff_of_support_subset hsupp).mpr hsum using 1
    funext l
    simp only [Function.comp_apply, contribution, dite_eq_left l.property]

end Langlands.Stabilization.Global
