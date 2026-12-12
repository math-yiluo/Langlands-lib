import Langlands.Representation.RealReductive.GlobalCharacterSeparation

/-! # Multiplicities in finite character sums on the full real group -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean
open scoped BigOperators

namespace Langlands.RealReductive

open private globalIntegratedOperator hasGlobalTrace_iff
  from Langlands.Representation.RealReductive.GlobalCharacterProof

universe u v w i j

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup A G} (μ : Measure G)
  [μ.IsHaarMeasure]

private theorem character_eq_of_equivalent {π τ : HilbertRepresentation.{v, w} G}
    (hπ : HasGlobalCharacter R π μ) (hτ : HasGlobalCharacter R τ μ)
    (h : π.IsEquivalent τ) (f : GlobalTestFunction R) :
    character π μ f = character τ μ f := by
  obtain ⟨e, he⟩ := h
  let T := globalIntegratedOperator R π μ f
  obtain ⟨hT, htr⟩ := (hasGlobalTrace_iff R π μ f _).mp (hπ.2.1 f)
  have hτtr := ((hasGlobalTrace_iff R τ μ f _).mp (hτ.2.1 f)).2
  let B : π.Space →L[ℂ] τ.Space := e.toContinuousLinearMap
  let D : τ.Space →L[ℂ] π.Space := e.symm.toContinuousLinearMap
  have hcomp : D.comp B = ContinuousLinearMap.id ℂ π.Space :=
    ContinuousLinearMap.ext e.symm_apply_apply
  have hconj : (B.comp T).comp D = globalIntegratedOperator R τ μ f := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e (T (e.symm (e x))) = globalIntegratedOperator R τ μ f (e x)
    rw [e.symm_apply_apply]
    change B (∫ g, f.val g • π.action g x ∂μ) = ∫ g, f.val g • τ.action g (e x) ∂μ
    have hi : Integrable (fun g => f.val g • π.action g x) μ :=
      integrable_compactSupport_action π.action π.continuous_action μ (globalTestWeight R f) x
    rw [← B.integral_comp_comm hi]
    congr 1
    funext g
    rw [map_smul]
    exact congrArg (fun y : τ.Space => f.val g • y) (he g x)
  have hcyc := (operatorTraceCyclicity π.Space τ.Space T B D hT).2.2
  rw [hcomp, ContinuousLinearMap.comp_id, hconj, hτtr, htr] at hcyc
  exact hcyc.symm

/-- The sum of the ordinary distribution characters of a finite family. -/
def finiteCharacterSum {ι : Type i} [Fintype ι] (π : ι → HilbertRepresentation.{v, w} G)
    (f : GlobalTestFunction R) : ℂ :=
  ∑ a, character (π a) μ f

private theorem sum_const_on_fibers {ι : Type i} {κ : Type j} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (p : ι → κ) (f : κ → ℂ) :
    (∑ a, f (p a)) = ∑ b, (Fintype.card {a // p a = b} : ℂ) * f b := by
  rw [← Fintype.sum_fiberwise' p f]
  simp

/-- Equal ordinary character sums of finite families of irreducible unitary
representations match the constituents with their multiplicities. -/
theorem exists_equiv_of_finiteCharacterSum_eq {ι : Type i} {κ : Type j} [Fintype ι] [Fintype κ]
    (π : ι → HilbertRepresentation.{v, w} G) (τ : κ → HilbertRepresentation.{v, w} G)
    (hπu : ∀ a, (π a).IsUnitary) (hτu : ∀ b, (τ b).IsUnitary)
    (hπirr : ∀ a, (π a).IsIrreducible) (hτirr : ∀ b, (τ b).IsIrreducible)
    (hπchar : ∀ a, HasGlobalCharacter R (π a) μ) (hτchar : ∀ b, HasGlobalCharacter R (τ b) μ)
    (h : ∀ f : GlobalTestFunction R, finiteCharacterSum μ π f = finiteCharacterSum μ τ f) :
    ∃ e : ι ≃ κ, ∀ a, (π a).IsEquivalent (τ (e a)) := by
  classical
  let ρ := Sum.elim π τ
  let s : Setoid (ι ⊕ κ) :=
    ⟨fun a b => (ρ a).IsEquivalent (ρ b), by
      constructor
      · intro a
        exact ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩
      · rintro a b ⟨e, he⟩
        refine ⟨e.symm, fun g y => ?_⟩
        obtain ⟨x, rfl⟩ := e.surjective y
        rw [← he g x, e.symm_apply_apply, e.symm_apply_apply]
      · rintro a b c ⟨e, he⟩ ⟨e', he'⟩
        refine ⟨e.trans e', fun g x => ?_⟩
        change e' (e ((ρ a).action g x)) = (ρ c).action g (e' (e x))
        rw [he, he']⟩
  let p : ι ⊕ κ → Quotient s := Quotient.mk s
  let _ : Fintype (Quotient s) := Fintype.ofSurjective p Quotient.mk_surjective
  let χ (b : Quotient s) := ρ b.out
  have hρchar (z : ι ⊕ κ) : HasGlobalCharacter R (ρ z) μ :=
    Sum.rec hπchar hτchar z
  have hχu (b : Quotient s) : (χ b).IsUnitary :=
    Sum.rec (motive := fun z => (ρ z).IsUnitary) hπu hτu b.out
  have hχirr (b : Quotient s) : (χ b).IsIrreducible :=
    Sum.rec (motive := fun z => (ρ z).IsIrreducible) hπirr hτirr b.out
  have hχsep (a b : Quotient s) (hab : a ≠ b) : ¬ (χ a).IsEquivalent (χ b) :=
    fun he => hab (Quotient.out_equiv_out.mp he)
  have hχchar (b : Quotient s) : HasGlobalCharacter R (χ b) μ := hρchar b.out
  have hρ (z : ι ⊕ κ) : (ρ z).IsEquivalent (χ (p z)) :=
    s.symm (Quotient.mk_out z)
  let p₁ (a : ι) := p (Sum.inl a)
  let p₂ (b : κ) := p (Sum.inr b)
  let n₁ (b : Quotient s) := Fintype.card {a // p₁ a = b}
  let n₂ (b : Quotient s) := Fintype.card {a // p₂ a = b}
  let c (b : Quotient s) : ℂ := (n₁ b : ℂ) - (n₂ b : ℂ)
  have hzero (f : GlobalTestFunction R) : (∑ b, c b * character (χ b) μ f) = 0 := by
    have h₁ (a : ι) : character (π a) μ f = character (χ (p₁ a)) μ f :=
      character_eq_of_equivalent μ (hπchar a) (hχchar _) (hρ (Sum.inl a)) f
    have h₂ (b : κ) : character (τ b) μ f = character (χ (p₂ b)) μ f :=
      character_eq_of_equivalent μ (hτchar b) (hχchar _) (hρ (Sum.inr b)) f
    dsimp only [c]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← sum_const_on_fibers p₁, ← sum_const_on_fibers p₂]
    simp_rw [← h₁, ← h₂]
    exact sub_eq_zero.mpr (h f)
  have hcard (b : Quotient s) : n₁ b = n₂ b := by
    have hb := globalCharacter_linearIndependent_of_pairwise_inequivalent R μ χ
      hχu hχirr hχsep hχchar c hzero b
    exact Nat.cast_injective (R := ℂ) (sub_eq_zero.mp hb)
  let ef (b : Quotient s) : {a // p₁ a = b} ≃ {a // p₂ a = b} :=
    Fintype.equivOfCardEq (hcard b)
  refine ⟨Equiv.ofFiberEquiv ef, fun a => ?_⟩
  exact Quotient.exact (Equiv.ofFiberEquiv_map ef a).symm

end Langlands.RealReductive
