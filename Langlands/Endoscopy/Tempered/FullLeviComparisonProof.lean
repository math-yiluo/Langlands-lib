import Langlands.Endoscopy.Tempered.FullLeviComparisonStatement
import Langlands.Endoscopy.Tempered.LeviNaturalityProof
import Langlands.Endoscopy.Tempered.LeviOccurrenceDescentProof

/-! # The factor relating the two connected averages

This file proves `FullLeviComparisonStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange
open scoped Classical

universe m h v x b j k t y a z

/-- A nonzero distribution on `M` that is invariant under weighting by the sign `χ` of an open
subgroup `H` is nonzero on the extension by zero of some test from a spanning family on a group
identified with `H`. -/
private theorem visibleOnMatches {M : Type m} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [T2Space M] (H : Subgroup M) (hH : IsOpen (H : Set M))
    (χ : M →* ℂˣ) (hloc : IsLocallyConstant fun g => (χ g : ℂ))
    (hχ : ∀ g, (χ g : ℂ) = if g ∈ H then 1 else -1)
    (D : Distribution M) (hne : D ≠ 0) (hD : ∀ f, D f = D (Character.weightedTest χ hloc f))
    {L : Type h} [Group L] [TopologicalSpace L] (α : L ≃ₜ* H)
    {X : Type a} {Z : Type z} (pull : X → SchwartzBruhat L) (Match : X → Z → Prop)
    (hspan : Submodule.span ℂ {φ | ∃ f g, Match f g ∧ pull f = φ} = ⊤) :
    ∃ f g, Match f g ∧ D (cosetTest H hH 1
      (Hecke.TestFunction.pullback α.symm.toHomeomorph (pull f))) ≠ 0 := by
  let E := (cosetTest H hH 1).comp
    (Hecke.TestFunction.pullback α.symm.toHomeomorph).toLinearMap
  by_contra! h
  have hzero : D.comp E = 0 := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨f,g,hfg,rfl⟩
    exact h f g hfg
  apply hne
  ext f
  let r := SchwartzBruhat.restrictClosed (H.isClosed_of_isOpen hH) f
  let l := Hecke.TestFunction.pullback α.toHomeomorph r
  have hp : Hecke.TestFunction.pullback α.symm.toHomeomorph l = r := by
    apply Hecke.TestFunction.ext
    intro g
    exact congrArg r (α.apply_symm_apply g)
  have he : E l = SchwartzBruhat.extendZero hH r := by
    change Hecke.TestFunction.leftTranslate 1 (SchwartzBruhat.extendZero hH
      (Hecke.TestFunction.pullback α.symm.toHomeomorph l)) = _
    rw [hp, Hecke.TestFunction.leftTranslate_one]
  have hs : f + Character.weightedTest χ hloc f = E l + E l := by
    rw [he]
    apply Hecke.TestFunction.ext
    intro g
    change f g + (χ g : ℂ) * f g =
      SchwartzBruhat.extendZero hH r g + SchwartzBruhat.extendZero hH r g
    rw [hχ]
    by_cases hg : g ∈ H
    · rw [ite_eq_left hg, one_mul, SchwartzBruhat.extendZero_apply_of_mem hH r hg]
      rfl
    · rw [ite_eq_right hg, SchwartzBruhat.extendZero_apply_of_not_mem hH r hg]
      simp
  have hval : D (E l) = 0 := LinearMap.congr_fun hzero l
  have hh := congrArg D hs
  rw [map_add, map_add, ← hD, hval, add_zero, ← two_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

/-- On a nonempty list of inequivalent irreducible admissible representations with extensions
for an automorphism of finite order, the sum of the twisted characters is nonzero. -/
private theorem nonzeroFullSum {M : Type m} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    (θ : M ≃* M) (hθ : Continuous θ) (hord : ∃ n : ℕ, 0 < n ∧ ∀ g, (⇑θ)^[n] g = g)
    {B : Type b} [Fintype B] [Nonempty B] {W : B → Type v} [∀ c, AddCommGroup (W c)]
    [∀ c, Module ℂ (W c)] (τ : ∀ c, Representation ℂ M (W c))
    (ha : ∀ c, IsAdmissible (τ c)) (hirr : ∀ c, (τ c).IsIrreducible)
    (hne : Pairwise fun c d => ¬ Nonempty ((τ c).Equiv (τ d)))
    (A : ∀ c, Extension θ (τ c)) :
    extensionCharacter μ τ ha (fun _ => 1) A ≠ 0 := by
  obtain ⟨n, hn, hiter⟩ := hord
  have hind := twistedDistribution_linearIndependent_of_iterate μ θ hθ n hn hiter τ ha hirr hne
    (fun c => (A c).toLinearMap) (fun c g => (A c).isIntertwining' g) (fun c => (A c).injective)
  intro h
  have hc := Fintype.linearIndependent_iffₛ.mp hind (fun _ => 1) (fun _ => 0)
    (by simpa only [extensionCharacter, zero_smul, Finset.sum_const_zero] using h)
  exact one_ne_zero (hc (Classical.arbitrary B))

set_option maxHeartbeats 1000000 in
/-- Zero extension gives a precise ratio, detected on a spanning set. -/
theorem fullLeviComparison : FullLeviComparisonStatement.{m,h,v,x,b,j,k,t,y,a,z} := by
  intro M _ _ _ _ _ _ _ _ μ _ H hH _ _ _ χ hloc hχ θ hθ hord hpres
    B _ W _ _ τ ha hirr hne δ hδ A Y _ T Full hfull hcommon L _ _ _ _ _ _ _ _ ν _ α w hμ hw
    R S J V _ _ π hπ K _ tag e htag he X Z pull extend Match u s t hs ht hmatch
  let D := extensionCharacter μ τ ha (fun _ => 1) A
  have applyD (f : SchwartzBruhat M) : D f =
      ∑ c, twistedDistribution μ (τ c) (ha c) (A c).toLinearMap f := by
    simp only [D, extensionCharacter, one_smul, LinearMap.sum_apply]
  have hD (f : SchwartzBruhat M) : D f = D (Character.weightedTest χ hloc f) := by
    obtain ⟨g,hg,hg'⟩ := hcommon f
    rw [applyD, applyD, hfull _ g hg, hfull _ g hg']
  have hnat := leviNaturality μ H χ hloc hχ θ hθ hord hpres τ ha hirr hne δ hδ A hD
  let d := fun c i => tag c ((e c).symm i)
  have hd (j : J) : ∃ c i, d c i = j := by
    obtain ⟨c,i,rfl⟩ := htag j
    exact ⟨c,e c i, by simp [d]⟩
  have he' (c : B) (i : (S c).I) : Nonempty (((S c).rep i).Equiv (π (d c i))) := by
    obtain ⟨j, rfl⟩ := (e c).surjective i
    have h : d c (e c j) = tag c j := by simp [d]
    rw [h]
    exact he c j
  obtain ⟨C, hC, htr⟩ := leviOccurrenceDescent μ H hH ν α θ w hμ hw τ ha A hnat S π hπ d hd he'
  refine ⟨C,hC,?_⟩
  let F := fun f => cosetTest H hH 1 (Hecke.TestFunction.pullback α.symm.toHomeomorph (pull f))
  have hsum (f : X) : ∑ c, ∑ i : K c,
      twistedDistribution ν (π (tag c i)) (hπ (tag c i)) (C (tag c i)).toLinearMap (pull f) =
        D (F f) := by
    rw [applyD]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold F
    rw [htr]
    exact (Equiv.sum_comp (e c).symm (fun i => twistedDistribution ν (π (tag c i))
      (hπ (tag c i)) (C (tag c i)).toLinearMap (pull f))).symm
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hval (f : X) (g : Z) (h : Match f g) : D (F f) = u * T (extend g) := by
    rw [applyD, hfull _ _ (hmatch f g h), map_smul, smul_eq_mul]
  dsimp only
  simp_rw [hsum]
  have hr (f : X) (g : Z) (h : Match f g) : (s : ℂ)⁻¹ * D (F f) =
      u * t / s * ((t : ℂ)⁻¹ * T (extend g)) := by
    rw [hval f g h]
    field_simp
  refine ⟨hr, fun hB hspan => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨f,g,hfg,hf⟩ := visibleOnMatches H hH χ hloc hχ D
      (nonzeroFullSum μ θ hθ hord τ ha hirr hne A) hD α pull Match hspan
    have hn : T (extend g) ≠ 0 := by
      intro hz
      apply hf
      change D (F f) = _
      rw [hval _ _ hfg, hz, mul_zero]
    have heq := (hr f g hfg).symm.trans (h f g hfg)
    exact (div_eq_one_iff_eq hs').mp (mul_right_cancel₀
      (mul_ne_zero (inv_ne_zero ht') hn) heq)
  · intro h f g hfg
    simpa only [h, div_self hs'] using hr f g hfg

end Langlands.Endoscopy.Tempered
