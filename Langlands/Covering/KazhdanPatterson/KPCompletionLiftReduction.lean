import Langlands.Covering.KazhdanPatterson.KPCompletionWithRoots
import Langlands.Covering.KazhdanPatterson.KPScalarPowerLiftTransport
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.RingEquivSteinberg
import Langlands.KTheory.HilbertNormResidueRingEquiv

/-! # Reduction of the discrete series lift to the Weil convention at finite places -/

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open IsDedekindDomain NumberField
open Classification (HasScalarCharacter)
open Covering.BrylinskiDeligne (SteinbergGroup)

attribute [local instance] trivialCoefficientAction

/-- Lift existence for a specified pairing and rank with only scalar power actions fixed. -/
def KPScalarPowerLiftAtPairing {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) : Prop :=
  ∀ (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K := steinbergKPCocycle hc ψ n hn (fun a => Subtype.ext a.property) H 0
    ∀ (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
      (∀ a : Fˣ, a ^ n = 1 → ω a = 1) → (∀ z : Fˣ, ‖((ω z : ℂˣ) : ℂ)‖ = 1) →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      π.IsIrreducible → JacquetLanglands.IsSquareIntegrable π →
      HasScalarCharacter π GeneralLinear.scalar ω → HasKPScalarPowerLift hn K H c D ε ω π

/-- The specialization to the inverse arithmetic pairing. -/
def KPWeilScalarPowerLiftAtField (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n E).Nonempty)
    (hn : (n : E) ≠ 0) : Prop :=
  KPScalarPowerLiftAtPairing r n hn (KTheory.hilbertNormResiduePairing hζ)⁻¹

section Change

variable {F E : Type} [Field F] [Field E] {r n : ℕ}

private theorem twistedCoverEquiv (e : F ≃+* E) (μ : rootsOfUnity n F ≃* rootsOfUnity n E)
    (hn : (n : F) ≠ 0) (hn' : (n : E) ≠ 0)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (hc' : (typeASteinbergProjection r E).ker ≤ Subgroup.center (TypeASteinbergGroup r E))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (ψ' : (typeASteinbergProjection r E).ker →* rootsOfUnity n E)
    (hρ : ∀ k, ψ' (typeASteinbergKernelMap e.toRingHom k) = μ (ψ k))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (H' : Eˣ →* Eˣ →* rootsOfUnity n E) (c : ℤ)
    (hH : ∀ a b, H' (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) = μ (H a b)) :
    let σ := (steinbergKPCocycle hc ψ n hn (fun a => Subtype.ext a.property) H 0).pointwiseMul
      (determinantTwist H c)
    let τ := (steinbergKPCocycle hc' ψ' n hn' (fun a => Subtype.ext a.property) H' 0).pointwiseMul
      (determinantTwist H' c)
    ∃ Φ : σ.Extension ≃* τ.Extension,
      (∀ y, projection τ (Φ y) = generalLinearRingEquiv e (projection σ y)) ∧
      (∀ a, Φ (inl σ a) = inl τ (μ a)) := by
  dsimp only
  rw [← steinbergKPCocycle_eq_twist_zero, ← steinbergKPCocycle_eq_twist_zero]
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  have hB (a : rootsOfUnity n E) : a ^ n = 1 := Subtype.ext a.property
  exact ⟨steinbergKPCocycleRingEquiv e μ hc hc' ψ ψ' hρ H H' c n hn hn' hA hB hH,
    steinbergKPCocycleRingEquiv_right e μ hc hc' ψ ψ' hρ H H' c n hn hn' hA hB hH,
    steinbergKPCocycleRingEquiv_inl e μ hc hc' ψ ψ' hρ H H' c n hn hn' hA hB hH⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem twistedCoverDiagonal [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) (t u : Fin r → Fˣ) :
    ((steinbergKPCocycle hc ψ n hn (fun a => Subtype.ext a.property) H 0).pointwiseMul
      (determinantTwist H c)) (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
  rw [← steinbergKPCocycle_eq_twist_zero]
  apply steinbergKPCocycle_diagonal _ _ _ _ _ _ _ (fun i => hψ (TypeARoot.simple i))
  intro x y
  change (H x y)⁻¹ * (H y x)⁻¹ = 1
  rw [← hilbertNormResiduePairing_skew hζ hH, mul_inv_cancel]

variable [CharZero F] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [CharZero E]

/-- The inverse arithmetic symbol at the target suffices for either choice of symbol
at the source, by allowing inversion on the group of coefficients. -/
theorem kpScalarPowerLiftAtPairing_of_inverse [NeZero n] (e : F ≃+* E)
    (he : Continuous e) (he' : Continuous e.symm)
    (hζ : (primitiveRoots n F).Nonempty) (hζ' : (primitiveRoots n E).Nonempty)
    (hn : (n : F) ≠ 0) (hn' : (n : E) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (h : KPWeilScalarPowerLiftAtField E r n hζ' hn') :
    KPScalarPowerLiftAtPairing r n hn H := by
  intro c hc ψ hψ K D ε ω hω hunit W _ _ π hi hs hact
  let H' := (KTheory.hilbertNormResiduePairing hζ')⁻¹
  let m := e.toMulEquiv.restrictRootsOfUnity n
  obtain ⟨μ, hμ⟩ : ∃ μ : rootsOfUnity n F ≃* rootsOfUnity n E,
      ∀ a b, H' (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) = μ (H a b) := by
    rcases hH with h₁ | h₂
    · refine ⟨m.trans (MulEquiv.inv _), fun a b => ?_⟩
      rw [h₁]
      exact congrArg Inv.inv (KTheory.hilbertNormResiduePairing_ringEquiv e he he' hζ hζ' a b)
    · refine ⟨m, fun a b => ?_⟩
      simp only [h₂, MonoidHom.inv_apply, map_inv]
      exact congrArg Inv.inv (KTheory.hilbertNormResiduePairing_ringEquiv e he he' hζ hζ' a b)
  have hc' := typeASteinberg_ker_le_center_of_ringEquiv e.symm hc
  let ψ' := μ.toMonoidHom.comp (ψ.comp (typeASteinbergKernelMap e.symm.toRingHom))
  have hρ (k : (typeASteinbergProjection r F).ker) :
      ψ' (typeASteinbergKernelMap e.toRingHom k) = μ (ψ k) := by
    have hk : typeASteinbergKernelMap e.symm.toRingHom (typeASteinbergKernelMap e.toRingHom k) = k :=
      Subtype.ext ((SteinbergGroup.congr (typeASteinbergData r) e).symm_apply_apply k.val)
    simp only [ψ', MonoidHom.comp_apply, hk, MulEquiv.coe_toMonoidHom]
  have hu (a : Eˣ) : Units.map e.toMonoidHom (Units.map e.symm.toMonoidHom a) = a :=
    Units.ext (e.apply_symm_apply a.val)
  have hψ' (α : TypeARoot (r + 1)) (a b : Eˣ) : ψ' (typeASteinbergDefect α a b) = H'⁻¹ a b := by
    change μ (ψ (typeASteinbergKernelMap e.symm.toRingHom (typeASteinbergDefect α a b))) = _
    rw [typeASteinbergKernelMap_defect, hψ]
    change μ (H (Units.map e.symm.toMonoidHom a) (Units.map e.symm.toMonoidHom b))⁻¹ = (H' a b)⁻¹
    rw [map_inv, ← hμ, hu, hu]
  let K' := steinbergKPCocycle hc' ψ' n hn' (fun a => Subtype.ext a.property) H' 0
  let σ := K.pointwiseMul (determinantTwist H c)
  let τ := K'.pointwiseMul (determinantTwist H' c)
  obtain ⟨Φ, hp, hk⟩ := twistedCoverEquiv e μ hn hn' hc hc' ψ ψ' hρ H H' c hμ
  let j : GeneralLinear r F ≃ₜ* GeneralLinear r E := generalLinearContinuousEquiv e he he'
  have hp' (y : τ.Extension) : projection σ (Φ.symm y) = j.symm (projection τ y) := by
    apply j.injective
    rw [j.apply_symm_apply]
    exact (hp (Φ.symm y)).symm.trans (congrArg (projection τ) (Φ.apply_symm_apply y))
  let D' : LocalSplitData (projection τ) := LocalSplitData.comap Φ.symm j.symm hp' D
  let ε' : FaithfulCoefficientCharacter (rootsOfUnity n E) :=
    ⟨ε.val.comp μ.symm.toMonoidHom, ε.property.comp μ.symm.injective⟩
  let ω' := ω.comp (Units.map e.symm.toMonoidHom)
  have hε (a) : ε'.val (μ a) = ε.val a := congrArg ε.val (μ.symm_apply_apply a)
  have hω' (a) : ω' (Units.map e.toMonoidHom a) = ω a :=
    congrArg ω (Units.ext (e.symm_apply_apply a.val))
  apply kpScalarPowerLiftTransport F E e he he' r n μ hn hn' K K' H H' c hμ D D' ε ε' hε
    (twistedCoverDiagonal hζ hn H c hH hc ψ hψ)
    (twistedCoverDiagonal hζ' hn' H' c (Or.inr rfl) hc' ψ' hψ') Φ hp hk ω ω' hω' W π
  refine h c hc' ψ' hψ' D' ε' ω' (fun a ha => hω _ ?_) (fun a => hunit _) W _
    ((isIrreducible_comp_continuousMulEquiv_iff π j.symm).mpr hi) (hs.comp_equiv j.symm) ?_
  · rw [← map_pow, ha, map_one]
  · intro a v
    change π ((generalLinearRingEquiv e).symm (GeneralLinear.scalar a)) v = _
    rw [generalLinearRingEquiv_symm, ← diagonalUnits_const_eq_scalar,
      generalLinearRingEquiv_diagonalUnits, diagonalUnits_const_eq_scalar]
    exact hact _ v

end Change

open GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Lift existence at finite completions of totally complex
number fields containing the roots of unity, with the Weil convention. -/
def KPCompletionScalarPowerLiftStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)),
    1 < n → ∀ r : ℕ, 1 < r → KPWeilScalarPowerLiftAtField (HeightOneSpectrum.adicAbv K v).Completion
      r n (KTheory.primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)

/-- Reduction from arbitrary local fields and prescribed central characters to the
finite completion assertion. -/
def KPCompletionLiftReductionStatement : Prop :=
  KPCompletionScalarPowerLiftStatement → KPSquareIntegrableLiftExistenceStatement

private theorem atPairing_of_completion (h : KPCompletionScalarPowerLiftStatement)
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hn1 : 1 < n) (r : ℕ) (hr : 1 < r) : KPScalarPowerLiftAtPairing r n hn H := by
  obtain ⟨K, hK, hnK, hcK, hζK, v, e, he, he'⟩ := kpCompletionWithRoots F n hζ
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  exact kpScalarPowerLiftAtPairing_of_inverse (r := r) e he he' hζ
    (KTheory.primitiveRoots_finitePlaceCompletion_nonempty hζK v) hn (kpFinitePlace_natCast_ne_zero (n := n) v)
    H hH (h K n hζK v hn1 r hr)

theorem kpCompletionLiftReduction : KPCompletionLiftReductionStatement := by
  intro h
  apply kpSquareIntegrableLiftExistence_of_higherRankScalarPowerLift
  intro F _ _ _ _ _ n _ hζ hn hA H hH hn1 r hr c hc ψ hψ K σ D ε ω hω hunit
  dsimp only
  intro W _ _ π hi hs hact
  exact atPairing_of_completion h F n hζ hn H hH hn1 r hr c hc ψ hψ D ε ω hω hunit W π hi hs hact

end Langlands.KazhdanPatterson
