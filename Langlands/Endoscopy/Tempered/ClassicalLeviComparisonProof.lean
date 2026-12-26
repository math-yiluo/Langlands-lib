import Langlands.Endoscopy.Tempered.ClassicalLeviComparisonStatement
import Langlands.Endoscopy.Tempered.FullLeviComparisonProof
import Langlands.Endoscopy.Tempered.LeviTargetRestrictionProof
import Langlands.Endoscopy.Tempered.LeviProductTransferProof

/-! # Proof of the classical Levi character comparison

This file proves `ClassicalLeviComparisonStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic
open scoped Classical

universe u v w i g r o a j t m h b x d₁ a₁ l₁ e₁ k₁ v₁ m₀ v₀ k₀ y₀ z₀

/-- If every `A₀ ξ` depends only on restriction to the open subgroup `N`, and the extensions
by zero of a spanning family of tests on `L ≅ N` have targets matching for all `ξ`, then every
test on `M` has one target matching both the test and its weighting by the sign `χ` of `N`. -/
private theorem commonOnComponent {M : Type m₀} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [T2Space M] (N : Subgroup M) (hN : IsOpen (N : Set M))
    {L : Type h} [Group L] [TopologicalSpace L] (β : L ≃ₜ* N)
    (χ : M →* ℂˣ) (hloc : IsLocallyConstant fun g => (χ g : ℂ))
    (hχ : ∀ g, (χ g : ℂ) = if g ∈ N then 1 else -1)
    {Ξ : Type z₀} {Y : Type y₀} [TopologicalSpace Y] (A₀ : Ξ → Distribution M)
    (D₀ : Ξ → Distribution Y)
    (hsupp : ∀ ξ (f g : SchwartzBruhat M), (∀ n : N, f (n : M) = g (n : M)) → A₀ ξ f = A₀ ξ g)
    (S : Set (SchwartzBruhat L)) (hspan : Submodule.span ℂ S = ⊤)
    (hS : ∀ f ∈ S, ∃ g, ∀ ξ, A₀ ξ (cosetTest N hN 1
      (Hecke.TestFunction.pullback β.symm.toHomeomorph f)) = D₀ ξ g) :
    ∀ f, ∃ g, (∀ ξ, A₀ ξ f = D₀ ξ g) ∧ ∀ ξ, A₀ ξ (Character.weightedTest χ hloc f) = D₀ ξ g := by
  let e := (cosetTest N hN 1).comp (Hecke.TestFunction.pullback β.symm.toHomeomorph).toLinearMap
  have hall (f : SchwartzBruhat L) : ∃ g, ∀ ξ, A₀ ξ (e f) = D₀ ξ g := by
    have hf : f ∈ Submodule.span ℂ S := by rw [hspan]; trivial
    induction hf using Submodule.span_induction with
    | mem f hf => exact hS f hf
    | zero => exact ⟨0, fun ξ => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨a,ha⟩ := hf
      obtain ⟨b,hb⟩ := hg
      exact ⟨a+b, fun ξ => by rw [map_add, map_add, ha, hb, map_add]⟩
    | smul c f _ hf =>
      obtain ⟨a,ha⟩ := hf
      exact ⟨c • a, fun ξ => by rw [map_smul, map_smul, ha, map_smul]⟩
  intro f
  let l := Hecke.TestFunction.pullback β.toHomeomorph
    (SchwartzBruhat.restrictClosed (N.isClosed_of_isOpen hN) f)
  have hel (n : N) : e l n.val = f n.val := by
    change Hecke.TestFunction.leftTranslate 1 (SchwartzBruhat.extendZero hN
      (Hecke.TestFunction.pullback β.symm.toHomeomorph l)) n.val = _
    rw [Hecke.TestFunction.leftTranslate_one, SchwartzBruhat.extendZero_apply_subtype]
    exact congrArg (SchwartzBruhat.restrictClosed (N.isClosed_of_isOpen hN) f) (β.apply_symm_apply n)
  obtain ⟨g,hg⟩ := hall l
  refine ⟨g, fun ξ => (hsupp ξ f (e l) fun n => (hel n).symm).trans (hg ξ), fun ξ => ?_⟩
  refine (hsupp ξ _ (e l) ?_).trans (hg ξ)
  intro n
  change (χ n.val : ℂ) * f n.val = _
  rw [hχ, ite_eq_left n.property, one_mul, hel]

/-- If every pure tensor of tests on a finite product has a match, then the images under a
linear equivalence of all matched tests span the whole space of tests. -/
private theorem pureSpan {ι : Type b} [Fintype ι] {H : ι → Type m}
    [∀ i, TopologicalSpace (H i)] [∀ i, T2Space (H i)]
    {L : Type h} [TopologicalSpace L]
    (pull : SchwartzBruhat (∀ i, H i) ≃ₗ[ℂ] SchwartzBruhat L)
    {Z : Type y₀} (Match : SchwartzBruhat (∀ i, H i) → Z → Prop)
    (hpure : ∀ f, ∃ g, Match (SchwartzBruhat.piTensor f) g) :
    Submodule.span ℂ {φ | ∃ f g, Match f g ∧ pull f = φ} = ⊤ := by
  rw [eq_top_iff]
  intro φ hφ
  clear hφ
  obtain ⟨f,rfl⟩ := pull.surjective φ
  have hf : f ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := H))) := by
    rw [SchwartzBruhat.span_piTensor]; trivial
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨h,rfl⟩ := hf
    obtain ⟨g,hg⟩ := hpure h
    exact Submodule.subset_span ⟨_,g,hg,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

set_option maxHeartbeats 6000000 in
/-- The classical Levi character comparison: `fullLeviComparison` applied to matches built
from factor matches, with its target computed by `leviTargetRestriction`. -/
theorem classicalLeviComparison : ClassicalLeviComparisonStatement.{u,v,w,i,g,r,o,a,j,t,m,h,b,x,
    d₁,a₁,l₁,e₁,k₁,v₁,m₀,v₀,k₀,y₀,z₀} := by
  intro W _ _ K B D x s Sᵣ idx E Lp Lm tp tm G _ _ _ _ _ P w _ _ _ _ ν _ I _ L J π hπ tag htag
    M _ _ _ _ _ _ _ _ ν₀ _ N hN _ _ _ β hβ χ hloc hχ θ₀ hθ₀ hord hpres hw V _ _ ρ hρ hirr hne
    perm hperm R A S e he ι _ _ r H _ _ _ _ _ _ _ _ _ μ _ α θ hθ Z _ _ _ _ _ _ _ _ _ κ _ Γ O E₁
    hmatch L₁ _ q R₀ _ _ τ ha Q δ hδ Y _ _ U hU ζ F T t ht hr hT hQ hF pull src tgt Ξ A₀ D₀ Λ u
    hsupp hsrc htgt hfull
  have hidx : 0 < idx := by
    unfold idx
    cases B.C.kind (B.P x).group <;> decide
  have hprod : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  have hc : ∀ i, Continuous (θ i) := by
    intro i
    have h := (continuous_apply i).comp (α.continuous.comp (w.levi.continuous.comp
      (α.symm.continuous.comp (continuous_mulSingle (A := H) i))))
    apply h.congr
    intro a
    change α (w.levi (α.symm (Pi.mulSingle i a))) i = θ i a
    rw [hθ, α.apply_symm_apply, Pi.mulSingle_eq_same]
  let Match := fun f g => ∀ γ, O.productSum γ f = E₁.productSum γ g
  have hspan : Submodule.span ℂ {φ | ∃ f g, Match f g ∧ pull f = φ} = ⊤ := by
    apply pureSpan pull Match
    intro f
    choose g hg using fun i => hmatch i (f i)
    exact ⟨SchwartzBruhat.piTensor g, (leviProductTransfer.{b,m,d₁,a₁,l₁,e₁,k₁,v₁,h,j,x} μ θ hc κ Γ O E₁).1 f g hg⟩
  let Full := fun f g => ∀ ξ, A₀ ξ f = D₀ ξ g
  have hmatch' : ∀ f g, Match f g → Full (src f) (u • tgt g) := by
    intro f g hfg ξ
    rw [hsrc, map_smul, smul_eq_mul, htgt, funext hfg]
  have hcommon : ∀ f, ∃ g, Full f g ∧ Full (Character.weightedTest χ hloc f) g := by
    apply commonOnComponent N hN β χ hloc hχ A₀ D₀ hsupp _ hspan
    rintro _ ⟨f,g,hfg,rfl⟩
    exact ⟨_, hmatch' f g hfg⟩
  obtain ⟨C,hC,hid,hiff⟩ := fullLeviComparison ν₀ N hN χ hloc hχ θ₀ hθ₀ hord hpres ρ hρ hirr hne
    perm hperm A T Full hfull hcommon ν β w.levi hβ hw S π hπ tag e htag he pull tgt Match u idx
    (∏ i, t i) hidx hprod hmatch'
  refine ⟨C,hC,?_⟩
  have hrest : ∀ i f, Q i f = (t i : ℂ)⁻¹ * F i (chartExtension (hU i) (ζ i) f) := by
    intro j f
    by_cases hj : j = r
    · subst j
      rw [hδ, hr, hF]
      have hb := leviTargetRestriction.{b,e₁,k₁,v₁,y₀,u,v,w,i,g,r,o}.1 B E.split.pos.param E.split.neg.param E.posPacket E.negPacket
      exact (DFunLike.congr_fun hb (pairExtension Lp Lm δ f)).symm
    · exact hQ j hj f
  have htgt' := (leviTargetRestriction.{b,e₁,k₁,v₁,y₀,u,v,w,i,g,r,o}.2 κ q τ ha).2 U hU ζ F T t hT (by
    intro i f
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hrest i f)
  have htarget (g : SchwartzBruhat (∀ i, Z i)) : (↑(∏ i, t i) : ℂ)⁻¹ * T (tgt g) =
      ∑ a : ∀ i, L₁ i, (∏ i, q i (a i)) * Character.distribution (Measure.pi κ)
        (FiniteTensor.external (fun i => τ i (a i)))
        (FiniteTensor.isAdmissible_external (fun i => τ i (a i)) (fun i => ha i (a i))) g := by
    simpa only [tgt, leviTarget, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using htgt' g
  intro Defines
  have hcalc : Defines (u * ↑(∏ i, t i) / idx) := by
    intro f g hfg
    rw [← htarget]
    exact hid f g hfg
  refine ⟨hcalc, fun hu => ?_, fun hocc hd => (hiff hocc hspan).mp ?_⟩
  · rw [hu, div_self (by exact_mod_cast hidx.ne')] at hcalc
    exact hcalc
  · intro f g hfg
    rw [htarget]
    exact hd f g hfg

end Langlands.Endoscopy.Tempered
