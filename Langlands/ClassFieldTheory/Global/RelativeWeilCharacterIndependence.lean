import Langlands.Representation.Character.CosetCharacterSpan
import Langlands.Automorphic.Unramified.HeckePowerTraceIndependenceProof
import Langlands.ClassFieldTheory.Global.RelativeWeilUnramifiedTwist
import Langlands.ClassFieldTheory.Global.RelativeWeilCharacterFactorization
import Langlands.Global.Factors.HeckeFiniteRamification
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionStatement

/-!
# Independence of continuous characters of `W_{E/K}` on Frobenius elements

Let `c` be an arithmetic class family and `E / K` a finite Galois extension of number fields.
Every continuous character of the relative Weil group `W_{E/K}` is
`reciprocityCharacter c K E δ` for a Hecke character `δ` of `K`. At `x ∈ W_{E/K}` its
value is `(δ (transfer c K E x))⁻¹`, by applying `transferCharacterFactorization` to
the inverse character. At a finite place `w` of `K` where `δ` and `E / K` are unramified,
`reciprocityCharacter_eq_finiteUniformizerValue` gives the value `δ_w(ϖ_w)` at the
image of a geometric Frobenius under a local relative Weil map. If a finite complex
combination of continuous characters of `W_{E/K}` vanishes at all positive powers of these
Frobenius images at almost every finite place, the corresponding combination of distinct
Hecke characters has vanishing power traces. Rank-one power-trace independence
(`heckePowerTraceIndependence`) then gives zero coefficients.
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.Representation.Character

variable {c : FundamentalClass.ClassFamily.{u}} {K E : Type u} [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra K E] [IsGalois K E]

/-- At an arithmetic class family, every continuous character of `W_{E/K}` has the form
`reciprocityCharacter c K E δ` for a Hecke character `δ` of `K`. Continuity uses the cocycle
product of the usual topology on `C_E` and the Krull topology on `Gal(E/K)`. -/
theorem exists_eq_reciprocityCharacter (hc : IsArithmeticClassFamily c)
    (χ : RelativeWeilGroup c K E →ₜ* ℂˣ) :
    ∃ δ : HeckeCharacter K, ∀ t, χ t = reciprocityCharacter c K E δ t := by
  have key : ∀ (f : RelativeWeilGroup c K E → ℂˣ) (τ : TopologicalSpace (E ≃ₐ[K] E)),
      krullTopology K E = τ → (letI := τ; Continuous f) →
      letI := relativeGaloisTopology K E
      Continuous f := by
    rintro f τ rfl hτ
    rw [krullTopology_eq_relativeGaloisTopology] at hτ
    exact hτ
  have hcont := key (fun t => (χ t)⁻¹) _ rfl χ.continuous.inv
  let := relativeGaloisTopology K E
  let ξ : RelativeWeilGroup c K E →ₜ* ℂˣ :=
    { toMonoidHom := (χ : RelativeWeilGroup c K E →* ℂˣ)⁻¹
      continuous_toFun := hcont }
  obtain ⟨δ, hδ⟩ := transferCharacterFactorization c hc K E ξ
  refine ⟨δ, fun t => ?_⟩
  have h := hδ t
  change (χ t)⁻¹ = δ (transfer c K E t) at h
  rw [reciprocityCharacter_apply, ← h, inv_inv]

/-- A finite complex combination `Φ` of continuous characters of `W_{E/K}` vanishes if, at
almost every finite place `w` of `K`, some local relative Weil map `ψ : W_{K_w} → W_{E/K}` at a
place of `E` above `w` satisfies `Φ (ψ(Fr_w) ^ k) = 0` for every `k > 0`, where `Fr_w` is the
chosen geometric Frobenius lift. -/
theorem eq_zero_of_mem_continuousCharacterSpan (hc : IsArithmeticClassFamily c)
    {Φ : RelativeWeilGroup c K E → ℂ}
    (hΦ : Φ ∈ continuousCharacterSpan (RelativeWeilGroup c K E))
    (hvan : ∀ᶠ w : FinitePlace K in Filter.cofinite, ∃ (t : FinitePlacesAbove E w)
        (e : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField w t.1))
        (ψ : Weil.Local.localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c K E),
        IsLocalRelativeWeilMap w t.1 e ψ ∧ ∀ k : ℕ, 0 < k →
          Φ (ψ (Weil.Local.localGeometricFrobenius (padicField w)) ^ k) = 0) :
    Φ = 0 := by
  classical
  have hres : FundamentalClass.Restriction c := by
    obtain ⟨_, _, _, h, _⟩ := hc
    exact h
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hΦ
  -- enumerate the characters occurring in the combination
  let en : Fin a.support.card ≃ a.support := a.support.equivFin.symm
  let χ : Fin a.support.card → (RelativeWeilGroup c K E →ₜ* ℂˣ) := fun i => (en i).1
  have hsum : ∀ f : (RelativeWeilGroup c K E →ₜ* ℂˣ) → ℂ,
      ∑ x ∈ a.support, f x = ∑ i, f (χ i) := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Fintype.sum_equiv en (fun i => f (χ i)) (fun x => f x.1) fun i => rfl).symm
  choose δ hδ using fun i => exists_eq_reciprocityCharacter hc (χ i)
  have hδinj : Function.Injective δ := by
    intro i j hij
    have h : χ i = χ j := by
      ext t
      rw [hδ i, hδ j, hij]
    exact en.injective (Subtype.ext h)
  choose Sδ hSδ using fun i => HeckeFunctionalEquation.exists_finset_isUnramifiedAt K (δ i)
  have hgood := (eventually_ramificationIdx_eq_one K E).and hvan
  have hfin := Filter.eventually_cofinite.mp hgood
  let S : Finset (FinitePlace K) := Finset.univ.biUnion Sδ ∪ hfin.toFinset
  have hunr : ∀ i v, v ∉ S → (δ i).IsUnramifiedAt v := fun i v hv =>
    hSδ i v fun h =>
      hv (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))
  have hzero := Automorphic.Unramified.heckePowerTraceIndependence K a.support.card δ hδinj S
    hunr (fun i => a (χ i)) ?_
  · have ha : a = 0 := by
      ext χ0
      by_cases hχ0 : χ0 ∈ a.support
      · have h0 := hzero (en.symm ⟨χ0, hχ0⟩)
        have hχen : χ (en.symm ⟨χ0, hχ0⟩) = χ0 := by simp [χ]
        rw [hχen] at h0
        simp [h0]
      · rw [Finsupp.notMem_support_iff] at hχ0
        simp [hχ0]
    rw [ha, Finsupp.sum_zero_index]
  · intro v hv π hπ k hk
    have hvgood : v ∉ hfin.toFinset := fun h => hv (Finset.mem_union_right _ h)
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hvgood
    obtain ⟨hram, t, e, ψ, hψ, hΦv⟩ := hvgood
    have h := hΦv k hk
    rw [Finsupp.sum, Finset.sum_apply, hsum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : t.1.asIdeal.LiesOver v.asIdeal := t.2
    have hval : ((χ i (ψ (Weil.Local.localGeometricFrobenius (padicField v))) : ℂˣ) : ℂ) =
        (δ i).finiteUniformizerValue v := by
      rw [hδ i, reciprocityCharacter_eq_finiteUniformizerValue c v t.1 hres (hram t.1 t.2) (δ i)
        (hunr i v hv) e ψ hψ _ (Weil.Local.localGeometricFrobenius_degree (padicField v))]
    simp only [Pi.smul_apply, smul_eq_mul, map_pow, Units.val_pow_eq_pow_val]
    rw [hval, HeckeCharacter.finiteComponent_eq_finiteUniformizerValue (δ i) v (hunr i v hv) π hπ]

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
