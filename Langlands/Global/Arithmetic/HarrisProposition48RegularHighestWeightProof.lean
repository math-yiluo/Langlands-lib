import Langlands.Global.Arithmetic.HarrisProposition48RegularHighestWeightStatement
import Langlands.Global.Arithmetic.HarrisProposition48InducedParameterRegularAlgebraicProof
import Langlands.Automorphic.CuspidalComplexParameterBridgeProof
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Regular highest weight from the induced complex-place parameters in Proposition 4.8

Proof of `Langlands.Global.Harris.Proposition48InducedParameterRegularHighestWeightStatement`.

Let `ξ` be a Hecke character of the CM field `E'`, algebraic after the twist of parity
`n - 1` for `n = [E' : E]`, with weights at distance at least `2` above every place of `E`
and conjugate inverse. At a place `w` of `E'` above a complex place `v` of `E`, the
parameter of `ξ` read in the coordinate of `v` has exponent `0` and weight `n - 1 - 2 m_w`
for an integer `m_w`; the spacing hypothesis, tested against `(z / z̄)^k` for
`k ∈ {-1, 0, 1}`, gives `|m_w - m_w'| ≥ 2` for distinct places `w ≠ w'`. The `z`- and
`z̄`-exponents `-m_w + (n - 1)/2` and `m_w - (n - 1) + (n - 1)/2` are then integral
translates of `(n - 1)/2` at mutual distance at least `2`, so sorting them in decreasing
order and subtracting `ρ` gives strictly decreasing integral highest weights. The
archimedean bridge `cuspidalComplexParameterBridgeTC` identifies the character of this
highest weight with the infinitesimal character of a cuspidal class with these parameters.
-/

noncomputable section

universe uF

set_option autoImplicit false

namespace Langlands.Global.Harris.InducedParameterRegularHighestWeight

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.LocalFactor.Archimedean
open Langlands.Automorphic.ComplexPlaceParameter
open Langlands.Global.AdelicFunctoriality
open InducedParameterRegularAlgebraic

/-! ## Sorting spaced exponents -/

/-- A family of `n` integral translates `p i + (n - 1)/2`, with `p i - p j ∉ {-1, 0, 1}` for
`i ≠ j`, is, up to order, the shift by `ρ` of a strictly decreasing integral weight: sort the
`p i` in decreasing order and add the index. -/
theorem exists_strictAnti_shift {n : ℕ} {f : Fin n → ℂ} (p : Fin n → ℤ)
    (hp : ∀ i, f i = (p i : ℂ) + ((n : ℂ) - 1) / 2)
    (hsep : ∀ i j, i ≠ j → ∀ k : ℤ, |k| ≤ 1 → p i ≠ p j + k) :
    ∃ μ : Fin n → ℤ, StrictAnti μ ∧
      (List.ofFn f).Perm (List.ofFn fun i => (μ i : ℂ) + rho n i) := by
  have hpInj : Function.Injective p := by
    intro i j hij
    by_contra hne
    exact hsep i j hne 0 (by norm_num) (by rw [hij, add_zero])
  let σ := Tuple.sort (fun i => OrderDual.toDual (p i))
  have hs : StrictMono (fun i => OrderDual.toDual (p (σ i))) :=
    (Tuple.monotone_sort (fun i => OrderDual.toDual (p i))).strictMono_of_injective
      (hpInj.comp σ.injective)
  let μ : Fin n → ℤ := fun i => p (σ i) + (i.val : ℤ)
  refine ⟨μ, ?_, ?_⟩
  · cases n with
    | zero => exact fun i => i.elim0
    | succ n =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ (i := i)
      have h := hs hlt
      change p (σ i.succ) < p (σ i.castSucc) at h
      have hne : σ i.castSucc ≠ σ i.succ := σ.injective.ne hlt.ne
      have h1 := hsep _ _ hne 1 (by norm_num)
      change p (σ i.succ) + ((i.val + 1 : ℕ) : ℤ) < p (σ i.castSucc) + (i.val : ℤ)
      omega
  · have hf : f ∘ σ = fun i => (μ i : ℂ) + rho n i := by
      funext i
      rw [Function.comp_apply, hp (σ i)]
      simp only [μ, Int.cast_add, Int.cast_natCast, rho]
      ring
    rw [← hf]
    exact (σ.ofFn_comp_perm f).symm

/-! ## Characters of exponent zero -/

/-- For `z ≠ 0`, `z / z̄ = (z / |z|)^2`. -/
theorem div_star_eq_sq {z : ℂ} (hz : z ≠ 0) : z / star z = (z / (‖z‖ : ℂ)) ^ 2 := by
  have hs : star z ≠ 0 := star_ne_zero.mpr hz
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hm : z * star z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [div_pow, div_eq_div_iff hs (pow_ne_zero 2 hn), ← hm]
  ring

/-- Two character data of exponent `0` whose weights differ by `2 k` differ by the character
`z ↦ (z / z̄)^k`. -/
theorem character_eq_mul_div_star_zpow (d d' : ComplexCharacterData) (hd : d.exponent = 0)
    (hd' : d'.exponent = 0) (k : ℤ) (hw : d.weight = d'.weight + 2 * k) (z : ℂˣ) :
    (d.character z : ℂ) = (d'.character z : ℂ) * ((z : ℂ) / star (z : ℂ)) ^ k := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hn : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hu : (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ≠ 0 := div_ne_zero hz hn
  rw [d.character_eq, d'.character_eq, hd, hd', mul_zero, Complex.cpow_zero, mul_one, mul_one,
    hw, div_star_eq_sq hz, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hu]
  norm_num

/-! ## The highest weights of the induced parameter -/

section Spaced

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']
  [IsCMField E']

/-- For a Hecke character `ξ` of `E'` that is algebraic after the twist of parity
`[E' : E] - 1`, has weights at distance at least `2` above every place of `E` and is
conjugate inverse, the Langlands sum over the places of `E'` above a complex place `v` of
`E` of the parameters of `ξ` matches strictly decreasing integral highest weights at both
embedding indices of `v`. -/
theorem exists_strictAnti_matchesHighestWeight {ξ : HeckeCharacter E'}
    (hAlg : IsAlgebraicAfterTwist (Module.finrank E E' - 1) ξ)
    (hSp : IsRelativelySpaced E ξ) (hCI : IsConjugateInverse ξ)
    (v : {v : InfinitePlace E // v.IsComplex}) {d : ℕ} (e : Fin d ≃ InfinitePlacesAbove E' v.1)
    (dξ : InfinitePlacesAbove E' v.1 → ComplexCharacterData)
    (hdξ : ∀ w, ξ.HasComplexPlaceParameter (complexPlaceAbove v w) (dξ w)) :
    ∃ μz μzBar : Fin d → ℤ, StrictAnti μz ∧ StrictAnti μzBar ∧
      MatchesHighestWeight d (complexPlaceLanglandsSum v e fun w => [dξ w])
        (fun i => (μz i : ℂ)) (fun i => (μzBar i : ℂ)) := by
  classical
  set n := Module.finrank E E' with hn
  obtain ⟨t, ht⟩ := hAlg
  -- the rank is the degree
  have hd : d = n := by
    rw [hn, ← card_infinitePlacesAbove_eq_finrank (L := E') v.1 v.2, ← Fintype.card_fin d]
    exact Fintype.card_congr e
  have hn1 : ((d : ℂ) - 1) = (((n - 1 : ℕ) : ℤ) : ℂ) := by
    have h1 : 1 ≤ n := Module.finrank_pos
    rw [hd, Int.cast_natCast, Nat.cast_sub h1, Nat.cast_one]
  -- the parameter of `ξ` at each place above `v`
  have hfacts : ∀ w : InfinitePlacesAbove E' v.1, (dξ w).exponent = 0 ∧
      ∃ p q : ℤ, (dξ w).weight = p - q ∧ p + q = ((n - 1 : ℕ) : ℤ) := by
    intro w
    have hwc : w.1.IsComplex := (complexPlaceAbove v w).2
    have hp : ∀ y : (InfiniteCompletion E' w.1)ˣ, ξ.infiniteComponent w.1 y =
        (dξ w).character (Units.map (extensionEmbedding w.1).toMonoidHom y) := hdξ w
    have hB : ∀ z : ℂˣ, ((dξ w).character z : ℂ) * ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ (n - 1) =
        (z : ℂ) ^ (t w.1.embedding) *
          star (z : ℂ) ^ (t (ComplexEmbedding.conjugate w.1.embedding)) := by
      intro z
      obtain ⟨y, rfl⟩ := exists_units_map_extensionEmbedding hwc z
      have h1 := infiniteComponent_mul_norm_pow t ht w.1 y
      rw [hp y] at h1
      exact h1
    have hC : ∀ z : ℂˣ, ((dξ w).character (complexConjugation z) : ℂ) =
        ((dξ w).character z : ℂ)⁻¹ := by
      intro z
      obtain ⟨y, rfl⟩ := exists_units_map_extensionEmbedding hwc z
      obtain ⟨y', hy'⟩ := exists_units_map_extensionEmbedding hwc
        (complexConjugation (Units.map (extensionEmbedding w.1).toMonoidHom y))
      have hyc : extensionEmbedding w.1 (y' : w.1.Completion) =
          star (extensionEmbedding w.1 (y : w.1.Completion)) := by
        have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) hy'
        exact h2
      have h1 := infiniteComponent_of_coordinate_conj hCI w.1 y y' hyc
      rw [hp y', hp y, hy'] at h1
      rw [h1, Units.val_inv_eq_inv_val]
    obtain ⟨h0, hw, hs⟩ := characterData_of_twist_conj (dξ w) (n - 1) _ _ hB hC
    exact ⟨h0, _, _, hw, hs⟩
  -- the transported parameters
  set T : InfinitePlacesAbove E' v.1 → ComplexCharacterData :=
    fun w => normParameter v w (dξ w) with hT
  have hTexp : ∀ w, (T w).exponent = 0 := by
    intro w
    simp only [hT, normParameter]
    split_ifs
    · exact (hfacts w).1
    · exact (hfacts w).1
  have hTweight : ∀ w, ∃ m : ℤ, (T w).weight = ((n - 1 : ℕ) : ℤ) - 2 * m := by
    intro w
    obtain ⟨p, q, hw, hs⟩ := (hfacts w).2
    simp only [hT, normParameter]
    split_ifs
    · exact ⟨q, by rw [hw]; omega⟩
    · exact ⟨p, by change -(dξ w).weight = _; rw [hw]; omega⟩
  choose m hm using hTweight
  have hTchar : ∀ w (x : (InfiniteCompletion E v.1)ˣ),
      ξ.infiniteComponent w.1
          (Units.map (NumberField.LiesOver.completionMap v.1 w.1).toMonoidHom x) =
        (T w).character (Units.map (extensionEmbedding v.1).toMonoidHom x) :=
    fun w x => infiniteComponent_completionMap v w (hdξ w) x
  -- the weights at distinct places are at distance at least `4`
  have hsep : ∀ w w', w ≠ w' → ∀ k : ℤ, |k| ≤ 1 → m w ≠ m w' + k := by
    intro w w' hne k hk hmk
    have hne' : w.1 ≠ w'.1 := fun h => hne (Subtype.ext h)
    have := w.2
    have := w'.2
    obtain ⟨x, hx⟩ := hSp v.1 w.1 w'.1 hne' (-k) (by rwa [abs_neg])
    apply hx
    rw [hTchar w x, hTchar w' x]
    apply character_eq_mul_div_star_zpow (T w) (T w') (hTexp w) (hTexp w') (-k)
    rw [hm w, hm w', hmk]
    ring
  -- the matching highest weights
  rw [complexPlaceLanglandsSum_singleton]
  change ∃ μz μzBar : Fin d → ℤ, StrictAnti μz ∧ StrictAnti μzBar ∧
    MatchesHighestWeight d (List.ofFn fun i => T (e i))
      (fun i => (μz i : ℂ)) (fun i => (μzBar i : ℂ))
  have hz : ∀ w, (T w).zExponent = ((-m w : ℤ) : ℂ) + ((d : ℂ) - 1) / 2 := by
    intro w
    rw [ComplexCharacterData.zExponent, hTexp w, zero_add, hm w, hn1]
    push_cast
    ring
  have hzBar : ∀ w, (T w).zBarExponent =
      ((m w - ((n - 1 : ℕ) : ℤ) : ℤ) : ℂ) + ((d : ℂ) - 1) / 2 := by
    intro w
    rw [ComplexCharacterData.zBarExponent, hTexp w, zero_sub, hm w, hn1]
    push_cast
    ring
  obtain ⟨μz, hμz, hpz⟩ := exists_strictAnti_shift
    (f := fun i => (T (e i)).zExponent) (fun i => -m (e i)) (fun i => hz (e i))
    (fun i j hij k hk h => hsep (e i) (e j) (e.injective.ne hij) (-k) (by rwa [abs_neg])
      (by omega))
  obtain ⟨μzBar, hμzBar, hpzBar⟩ := exists_strictAnti_shift
    (f := fun i => (T (e i)).zBarExponent) (fun i => m (e i) - ((n - 1 : ℕ) : ℤ))
    (fun i => hzBar (e i))
    (fun i j hij k hk h => hsep (e i) (e j) (e.injective.ne hij) k hk (by omega))
  refine ⟨μz, μzBar, hμz, hμzBar, List.length_ofFn, ?_, ?_⟩
  · rw [List.map_ofFn]
    exact hpz
  · rw [List.map_ofFn]
    exact hpzBar

end Spaced

end Langlands.Global.Harris.InducedParameterRegularHighestWeight

namespace Langlands.Global.Harris

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.Automorphic.ComplexPlaceParameter
open InducedParameterRegularAlgebraic InducedParameterRegularHighestWeight

/-- **Regular highest weight from the induced parameters** (Harris 1998, Proposition 4.8, in
the form used with Henniart 2001, §5.5). A cuspidal class over `E` with the complex-place
parameters of the representation induced from an algebraic, conjugate-inverse `ξ` with weights
at distance at least `2` above every place of `E` has regular highest weight. -/
theorem proposition48InducedParameterRegularHighestWeight :
    Proposition48InducedParameterRegularHighestWeightStatement.{uF} := by
  intro Q hAlg hSp hCI r c hc
  obtain ⟨S, rfl⟩ := Quotient.exists_rep c
  choose ds hds hind using hc
  have hds' : ∀ v, S.realization.HasComplexPlaceParameter v (ds v) := fun v => hds v
  obtain ⟨⟨θ, hθ, hθu⟩, hAct⟩ := cuspidalComplexParameterBridgeTC.{0}.2.1 Q.E r S ds hds'
  have key : ∀ v, ∃ μz μzBar : Fin (r + 1) → ℤ, StrictAnti μz ∧ StrictAnti μzBar ∧
      MatchesHighestWeight (r + 1) (ds v) (fun i => (μz i : ℂ)) (fun i => (μzBar i : ℂ)) := by
    intro v
    obtain ⟨d, e, dξ, hdξ, hperm⟩ := hind v
    have hlen : (ds v).length = r + 1 := (hds' v).1
    have hlen' : d = r + 1 := by
      rw [← hlen, hperm.length_eq, complexPlaceLanglandsSum_singleton, List.length_ofFn]
    subst hlen'
    obtain ⟨μz, μzBar, hz, hzBar, hm⟩ :=
      exists_strictAnti_matchesHighestWeight hAlg hSp hCI v e dξ hdξ
    exact ⟨μz, μzBar, hz, hzBar, (matchesHighestWeight_iff_of_perm hperm _ _).mpr hm⟩
  choose μz μzBar hz hzBar hm using key
  let ν : ArchimedeanGL.EmbeddingIndex Q.E → Fin (r + 1) → ℤ
    | .inl _ => fun i => -(i.val : ℤ)
    | .inr (v, false) => μz v
    | .inr (v, true) => μzBar v
  have hν : ∀ j, StrictAnti (ν j) := by
    rintro (w | ⟨v, b⟩)
    · intro i j hij
      change -(j.val : ℤ) < -(i.val : ℤ)
      have : i.val < j.val := hij
      omega
    · cases b
      · exact hz v
      · exact hzBar v
  have hψ := ArchimedeanGL.isHighestWeightCharacter_globalHighestWeightCharacter Q.E (r + 1)
    (fun j i => (ν j i : ℂ))
  have he := hθu _ ⟨_, hψ, fun v => hm v⟩
  exact (S.isoClass_hasRegularHighestWeight_iff).mpr ⟨θ, ⟨ν, hν, he ▸ hψ⟩, hAct θ hθ⟩

end Langlands.Global.Harris
