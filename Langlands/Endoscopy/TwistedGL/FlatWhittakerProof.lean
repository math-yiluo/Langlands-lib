import Langlands.Endoscopy.TwistedGL.FlatWhittakerStatement
import Langlands.Representation.NormalizedIntertwining.CocycleCompactWhittaker
import Langlands.Representation.RankinSelberg.TwoBlockDeformationAnalytic
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Constancy of the twisted Whittaker sign along a parameter line -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

set_option autoImplicit false

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker Jacquet.Localization
open Plancherel.UnramifiedOperatorFamily

universe u v z

section Countable

/-- Two vectors, each detected at some parameter by every member of a countable
family of entire projections, cannot both be killed at every parameter by one
member of the family. -/
private theorem false_of_detected_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : ℕ → ℂ → V →ₗ[ℂ] V)
    (hP : ∀ (k : ℕ) (w : V) (ℓ : V →ₗ[ℂ] ℂ) (y : ℂ), AnalyticAt ℂ (fun x => ℓ (P k x w)) y)
    (v₁ v₂ : V) (z₁ z₂ : ℂ) (h₁ : ∀ k, P k z₁ v₁ ≠ 0) (h₂ : ∀ k, P k z₂ v₂ ≠ 0)
    (h : ∀ y, ∃ k, P k y v₁ = 0 ∨ P k y v₂ = 0) : False := by
  choose ℓ₁ hℓ₁ using fun k => Module.Projective.exists_dual_eq_one ℂ (h₁ k)
  choose ℓ₂ hℓ₂ using fun k => Module.Projective.exists_dual_eq_one ℂ (h₂ k)
  have hcount (ℓ : ℕ → Module.Dual ℂ V) (w : V) (z' : ℂ) (hℓ : ∀ k, ℓ k (P k z' w) = 1)
      (k : ℕ) : {y | ℓ k (P k y w) = 0}.Countable := by
    by_contra hn
    have h0 := RankinSelberg.TwoBlockDeformation.eq_zero_of_not_countable
      (fun y => (hP k w (ℓ k) y).differentiableAt) hn z'
    rw [hℓ k] at h0
    exact one_ne_zero h0
  have hcover : (Set.univ : Set ℂ) ⊆
      ⋃ k, ({y | ℓ₁ k (P k y v₁) = 0} ∪ {y | ℓ₂ k (P k y v₂) = 0}) := by
    intro y _
    obtain ⟨k, hk⟩ := h y
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rcases hk with hk | hk
    · left
      change ℓ₁ k (P k y v₁) = 0
      rw [hk, map_zero]
    · right
      change ℓ₂ k (P k y v₂) = 0
      rw [hk, map_zero]
  have hc := (Set.countable_iUnion fun k =>
    (hcount ℓ₁ v₁ z₁ hℓ₁ k).union (hcount ℓ₂ v₂ z₂ hℓ₂ k)).mono hcover
  exact Cardinal.not_countable_real (by simpa using hc.preimage Complex.ofReal_injective)

end Countable

section Average

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local notation "T₀" => F.canonicalTopologicalData
local instance flatWhittakerTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance flatWhittakerTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

variable {n : ℕ} {B : BlockShape n}
  (ρ : Blocks.{u, v} (F := F) F.canonicalTopologicalData B)

variable {U : Subgroup (GeneralLinear n F.Carrier)} {χ : U →* ℂˣ}
  (hχ : IsOpen (χ.ker : Set U)) (H : OpenSubgroup U) (hH : IsCompact (H : Set U))

/-- The character average over `H` at parameter `s`, transported to the compact
model at zero. -/
private def flatAverage (s : Fin B.length → ℂ) :
    Module.End ℂ (induced (F := F) T₀ B ρ 0) :=
  (extendParameterEquiv ρ 0 s).symm.toLinearMap.comp
    ((characterAverage (ρ := (induced T₀ B ρ s).representation) (N := U) (χ := χ)
      (induced T₀ B ρ s).isSmooth hχ H hH).comp (extendParameterEquiv ρ 0 s).toLinearMap)

private theorem flatAverage_apply (s : Fin B.length → ℂ) (v : induced T₀ B ρ 0) :
    flatAverage ρ hχ H hH s v = (extendParameterEquiv ρ 0 s).symm
      (characterAverage (induced T₀ B ρ s).isSmooth hχ H hH (extendParameterEquiv ρ 0 s v)) :=
  rfl

set_option maxHeartbeats 1100000 in
private theorem flatAverage_chartFormula (v : induced T₀ B ρ 0) :
    ∃ (I : Type u) (_ : Fintype I) (a : I → ℂ) (g : I → GeneralLinear n F.Carrier),
      ∀ s : Fin B.length → ℂ,
        compactRestriction (T := T₀) (B := B) (π := ρ) (s := 0)
          (flatAverage ρ hχ H hH s v) =
          ∑ i, a i • compactChartTranslation ρ (Equiv.refl _) (g i)
            (parameterPoint T₀ s) (compactRestriction (π := ρ) (s := 0) v) := by
  classical
  let j : H →* GeneralLinear n F.Carrier := U.subtype.comp H.toSubgroup.subtype
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  let K : Subgroup H := (rightStabilizer v).toSubgroup.comap j ⊓ (χ.comp H.toSubgroup.subtype).ker
  have hK : IsOpen (K : Set H) := by
    rw [Subgroup.coe_inf, Subgroup.coe_comap, ← MonoidHom.comap_ker, Subgroup.coe_comap]
    exact ((rightStabilizer v).isOpen.preimage hj).inter (hχ.preimage continuous_subtype_val)
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let : IsTopologicalGroup U := inferInstance
  let : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup (H : Subgroup U))
  let : Finite (H ⧸ K) := Subgroup.quotient_finite_of_isOpen K hK
  let : Fintype (H ⧸ K) := Fintype.ofFinite _
  let a := fun c : H ⧸ K => (Fintype.card (H ⧸ K) : ℂ)⁻¹ * (χ (Quotient.out c : H) : ℂ)⁻¹
  let g := fun c : H ⧸ K => j (Quotient.out c)
  refine ⟨H ⧸ K, inferInstance, a, g, ?_⟩
  intro s
  let v' := extendParameterEquiv ρ 0 s v
  have hfix (k : H) (hk : k ∈ K) :
      (χ (k : U) : ℂ)⁻¹ • (induced T₀ B ρ s).representation (j k) v' = v' := by
    have hker : χ (k : U) = 1 := hk.2
    rw [hker, Units.val_one, inv_one, one_smul]
    apply compactRestriction_injective s
    funext x
    exact inducedEval_extendParameter_mul v s hk.1 x.val
  have hsum := characterAverage_eq_quotient_sum (induced T₀ B ρ s).isSmooth hχ H hH v' K hfix
  change compactRestriction (extendParameterEquiv ρ s 0
    (characterAverage (induced T₀ B ρ s).isSmooth hχ H hH v')) = _
  rw [compactRestriction_extendParameterEquiv, hsum, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_smul]
  have ht := compactChartTranslation_parameterPoint (π := ρ) (Equiv.refl _) (g c) s v'
  have hv : compactRestriction v' = compactRestriction v :=
    compactRestriction_extendParameterEquiv 0 s v
  exact congrArg (fun w : CompactChart T₀ B ρ => a c • w)
    (ht.symm.trans (congrArg (compactChartTranslation ρ (Equiv.refl _) (g c)
      (parameterPoint T₀ s)) hv))

set_option maxHeartbeats 1100000 in
private theorem isEntireFamily_flatAverage (v : induced T₀ B ρ 0) :
    IsEntireFamily (ι := Fin B.length) (fun s => flatAverage ρ hχ H hH s v) := by
  classical
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (compactRestriction (π := ρ) (s := 0))
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0))
  obtain ⟨I, _, a, g, he⟩ := flatAverage_chartFormula ρ hχ H hH v
  have ha (i : I) : IsEntireFamily (fun s : Fin B.length → ℂ =>
      compactChartTranslation ρ (Equiv.refl _) (g i) (parameterPoint T₀ s)
        (compactRestriction v)) := by
    obtain ⟨m, b, w, hw⟩ := compactChartTranslation_polynomial ρ (Equiv.refl _) (g i)
      (compactRestriction v)
    exact ⟨m, fun j => regularEval T₀ (b j), w, fun j => isEntire_regularEval T₀ (b j),
      fun s => hw ⟨parameterPoint T₀ s, Set.mem_univ _⟩⟩
  have hsum := (IsEntireFamily.sum Finset.univ
    (fun i _ => (ha i).smul (IsEntire.const (a i)))).map r
  convert hsum using 1
  funext s
  exact (DFunLike.congr_fun hr _).symm.trans (congrArg r (he s))

/-- Along the complex line through `s`, every linear form of the transported
average of a fixed vector is entire. -/
private theorem analyticAt_flatAverage (w : induced T₀ B ρ 0)
    (ℓ : induced T₀ B ρ 0 →ₗ[ℂ] ℂ) (s : Fin B.length → ℂ) (y : ℂ) :
    AnalyticAt ℂ (fun x : ℂ => ℓ (flatAverage ρ hχ H hH (x • s) w)) y := by
  obtain ⟨m, c, e, hc, he⟩ := (isEntireFamily_flatAverage ρ hχ H hH w).map ℓ
  have ha := IsEntire.finsetSum Finset.univ (fun i _ => (hc i).mul (IsEntire.const (e i)))
  have hb : (fun r => ℓ (flatAverage ρ hχ H hH r w)) = fun r => ∑ i, c i r * e i := funext he
  have hc' : IsEntire (fun r => ℓ (flatAverage ρ hχ H hH r w)) := hb.symm ▸ ha
  have hs : AnalyticAt ℂ (fun x : ℂ => x • s) y :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight s).analyticAt y
  exact (hc' (y • s) (Set.mem_univ _)).comp (f := fun x : ℂ => x • s) hs

/-- Equivariant functionals do not see the transported average. -/
private theorem functional_flatAverage (s : Fin B.length → ℂ)
    (J : functionals U χ (induced T₀ B ρ s).representation) (v : induced T₀ B ρ 0) :
    J.val (extendParameterEquiv ρ 0 s (flatAverage ρ hχ H hH s v)) =
      J.val (extendParameterEquiv ρ 0 s v) := by
  rw [flatAverage_apply, LinearEquiv.apply_symm_apply]
  exact functional_characterAverage _ _ _ _ J _

/-- Let two vectors of the compact model each be detected by an equivariant
functional at some point of the line through `s`. Then it is impossible that at
every point of the line one of them is killed by an equivariant functional
whose kernel lies in the character relations. -/
private theorem false_of_line_detection
    (hχ : IsOpen (χ.ker : Set U))
    (S : ℕ → OpenSubgroup U) (hS : ∀ k, IsCompact (S k : Set U))
    (hmono : Monotone S) (hcover : ∀ u : U, ∃ k, u ∈ S k)
    (s : Fin B.length → ℂ) (v₁ v₂ : induced T₀ B ρ 0) (z₁ z₂ : ℂ)
    {t₂ : Fin B.length → ℂ} (ht₂ : z₂ • s = t₂)
    (J₁ : functionals U χ (induced T₀ B ρ (z₁ • s)).representation)
    (J₂ : functionals U χ (induced T₀ B ρ t₂).representation)
    (h₁ : J₁.val (extendParameterEquiv ρ 0 (z₁ • s) v₁) ≠ 0)
    (h₂ : J₂.val (extendParameterEquiv ρ 0 t₂ v₂) ≠ 0)
    (h : ∀ y : ℂ, ∃ J : functionals U χ (induced T₀ B ρ (y • s)).representation,
      LinearMap.ker J.val ≤ relations (induced T₀ B ρ (y • s)).representation U χ ∧
      (J.val (extendParameterEquiv ρ 0 (y • s) v₁) = 0 ∨
        J.val (extendParameterEquiv ρ 0 (y • s) v₂) = 0)) :
    False := by
  subst ht₂
  let P : ℕ → ℂ → Module.End ℂ (induced T₀ B ρ 0) :=
    fun k y => flatAverage ρ hχ (S k) (hS k) (y • s)
  have hP (k : ℕ) (w : induced T₀ B ρ 0) (ℓ : induced T₀ B ρ 0 →ₗ[ℂ] ℂ) (y : ℂ) :
      AnalyticAt ℂ (fun x => ℓ (P k x w)) y :=
    analyticAt_flatAverage ρ hχ (S k) (hS k) w ℓ s y
  have hdet (y : ℂ) (J : functionals U χ (induced T₀ B ρ (y • s)).representation)
      (w : induced T₀ B ρ 0) (hw : J.val (extendParameterEquiv ρ 0 (y • s) w) ≠ 0) (k : ℕ) :
      P k y w ≠ 0 := by
    intro h0
    apply hw
    rw [← functional_flatAverage ρ hχ (S k) (hS k) (y • s) J w]
    change J.val (extendParameterEquiv ρ 0 (y • s) (P k y w)) = 0
    rw [h0, map_zero, map_zero]
  have hkill (y : ℂ) (w : induced T₀ B ρ 0)
      (hw : extendParameterEquiv ρ 0 (y • s) w ∈
        relations (induced T₀ B ρ (y • s)).representation U χ) :
      ∃ k, P k y w = 0 := by
    obtain ⟨k, hk⟩ := eventually_characterAverage_eq_zero
      (induced T₀ B ρ (y • s)).isSmooth hχ S hS hmono hcover hw
    refine ⟨k, ?_⟩
    change flatAverage ρ hχ (S k) (hS k) (y • s) w = 0
    rw [flatAverage_apply, hk k le_rfl, map_zero]
  have hcov (y : ℂ) : ∃ k, P k y v₁ = 0 ∨ P k y v₂ = 0 := by
    obtain ⟨J, hJ, hJv⟩ := h y
    rcases hJv with h0 | h0
    · obtain ⟨k, hk⟩ := hkill y v₁ (hJ h0)
      exact ⟨k, Or.inl hk⟩
    · obtain ⟨k, hk⟩ := hkill y v₂ (hJ h0)
      exact ⟨k, Or.inr hk⟩
  exact false_of_detected_pair P hP v₁ v₂ z₁ z₂ (hdet z₁ J₁ v₁ h₁) (hdet z₂ J₂ v₂ h₂) hcov

end Average

section Kernel

/-- A nonzero generator of the functional space has its kernel inside the
character relations. -/
private theorem kernel_le_relations_of_generator {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {n : ℕ} {U : Subgroup (GeneralLinear n F.Carrier)} {χ : U →* ℂˣ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GeneralLinear n F.Carrier) V) (Ω : functionals U χ σ) (hΩ : Ω ≠ 0)
    (hspan : ∀ ℓ : functionals U χ σ, ∃ a : ℂ, ℓ = a • Ω) :
    LinearMap.ker Ω.val ≤ relations σ U χ := by
  have htop : (ℂ ∙ Ω) = ⊤ := by
    rw [eq_top_iff]
    intro ℓ _
    obtain ⟨a, rfl⟩ := hspan ℓ
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self Ω)
  let E := ((LinearEquiv.toSpanNonzeroSingleton ℂ _ Ω hΩ).trans
    (LinearEquiv.ofTop _ htop)).symm
  exact functionalKernel_le_relations σ E Ω (fun h => hΩ (Subtype.ext h))

/-- The entrywise character of the upper unipotent group has open kernel. -/
private theorem isOpen_ker_entrywiseCharacter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (n : ℕ) :
    letI := F.canonicalTopologicalData.topology
    IsOpen ((entrywiseCharacter ψ.complex n).ker : Set (upperUnipotent n F.Carrier)) := by
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  have := F.canonicalTopologicalData.localField
  cases n with
  | zero =>
    rw [entrywiseCharacter_rankZero, MonoidHom.ker_one]
    exact isOpen_univ
  | succ m =>
    let := F.canonicalTopologicalData.upperUnipotentNonarchimedean (m + 1)
    rw [entrywiseCharacter_eq_standardCharacter]
    exact isOpen_ker_of_continuous_complex_character _ (standardCharacterContinuous ψ m).continuous

/-- The parameter transport from a parameter to itself is the identity. -/
private theorem extendParameterEquiv_self_apply {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {T : F.TopologicalData} {n : ℕ} {B : BlockShape n} (π : Blocks.{u, v} T B)
    (t : Fin B.length → ℂ) (x : induced T B π t) : extendParameterEquiv π t t x = x :=
  compactRestriction_injective t (compactRestriction_extendParameterEquiv t t x)

end Kernel

/-- A compact model involution, twisted equivariant along the complex line
through `s` where the Whittaker functionals form a line, and fixing a nonzero
Whittaker functional at zero, fixes every Whittaker functional along the line. -/
theorem flatWhittaker : FlatWhittakerStatement.{u, v, z} := by
  intro p _ F K _ _ c hc ψ n D π s T I L hψ hmult W hW hequiv hzero z₀ Ω f
  let := F.canonicalTopologicalData.topology
  by_contra hne
  let E := fun t : Fin D.length → ℂ => extendParameterEquiv π 0 t
  have hflat (t : Fin D.length → ℂ) (x : induced T D π 0) :
      flatOperator W t (E t x) = E t (W x) := by
    change extendParameterEquiv π 0 t (W ((extendParameterEquiv π 0 t).symm
      (extendParameterEquiv π 0 t x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hψc (x : F.Carrier) : ψ.complex (c x) = ψ.complex x := by
    rw [UnitaryAdditiveCharacter.complex_apply, UnitaryAdditiveCharacter.complex_apply, hψ x]
  -- A vector of the `+1` eigenspace detected at zero.
  obtain ⟨Ω₀, hΩ₀, hΩ₀W⟩ := hzero
  obtain ⟨f₀, hf₀⟩ : ∃ f₀, Ω₀.val f₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hΩ₀ (Subtype.ext (LinearMap.ext hcon))
  let vp := f₀ + W f₀
  have hvp : W vp = vp := by
    change W (f₀ + W f₀) = f₀ + W f₀
    rw [map_add, hW f₀, add_comm]
  have hΩvp : Ω₀.val (extendParameterEquiv π 0 0 vp) ≠ 0 := by
    rw [extendParameterEquiv_self_apply]
    change Ω₀.val (f₀ + W f₀) ≠ 0
    rw [map_add, hΩ₀W, ← two_mul]
    exact mul_ne_zero two_ne_zero hf₀
  -- A vector of the `-1` eigenspace detected at `z₀`.
  let g := (E (z₀ • s)).symm f
  let vm := g - W g
  have hvm : W vm = -vm := by
    change W (g - W g) = -(g - W g)
    rw [map_sub, hW g, neg_sub]
  have hΩvm : Ω.val (E (z₀ • s) vm) ≠ 0 := by
    have hg : E (z₀ • s) g = f := LinearEquiv.apply_symm_apply _ f
    change Ω.val (E (z₀ • s) (g - W g)) ≠ 0
    rw [map_sub, map_sub, ← hflat, hg]
    exact sub_ne_zero.mpr (Ne.symm hne)
  -- At every point of the line one of the two vectors is killed by the Whittaker line.
  have hsign (y : ℂ) : ∃ J : L (y • s),
      LinearMap.ker J.val ≤ relations (I (y • s)) (upperUnipotent n F.Carrier)
        (entrywiseCharacter ψ.complex n) ∧
      (J.val (E (y • s) vm) = 0 ∨ J.val (E (y • s) vp) = 0) := by
    obtain ⟨Ωy, hΩy, hspan⟩ := hmult y
    refine ⟨Ωy, kernel_le_relations_of_generator (I (y • s)) Ωy hΩy hspan, ?_⟩
    let Λ : L (y • s) := ⟨Ωy.val ∘ₗ (flatOperator W (y • s)).toLinearMap, by
      intro u x
      change Ωy.val (flatOperator W (y • s) (I (y • s) u x)) =
        (entrywiseCharacter ψ.complex n u : ℂ) * Ωy.val (flatOperator W (y • s) x)
      rw [hequiv y]
      have h := Ωy.property (upperTwist c hc n u) (flatOperator W (y • s) x)
      rw [entrywiseCharacter_upperTwist c hc ψ.complex hψc u] at h
      exact h⟩
    obtain ⟨a, ha⟩ := hspan Λ
    have hval (x : induced T D π 0) :
        Ωy.val (E (y • s) (W x)) = a * Ωy.val (E (y • s) x) := by
      have h := congrArg (fun J : L (y • s) => J.val (E (y • s) x)) ha
      change Ωy.val (flatOperator W (y • s) (E (y • s) x)) = a * Ωy.val (E (y • s) x) at h
      rw [hflat] at h
      exact h
    have hp := hval vp
    have hm := hval vm
    rw [hvp] at hp
    rw [hvm, map_neg, map_neg] at hm
    by_cases hX : Ωy.val (E (y • s) vp) = 0
    · exact Or.inr hX
    · left
      have ha1 : a = 1 := by
        have h1 : (1 - a) * Ωy.val (E (y • s) vp) = 0 := by linear_combination hp
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hX)).symm
      rw [ha1] at hm
      linear_combination (-1 / 2 : ℂ) * hm
  exact false_of_line_detection π (isOpen_ker_entrywiseCharacter F ψ n)
    (RankinSelberg.TwoBlockDeformation.unipotentExhaustion F n)
    (RankinSelberg.TwoBlockDeformation.isCompact_unipotentExhaustion F n)
    (RankinSelberg.TwoBlockDeformation.monotone_unipotentExhaustion F n)
    (RankinSelberg.TwoBlockDeformation.exists_mem_unipotentExhaustion F n)
    s vm vp z₀ 0 (zero_smul ℂ s) Ω Ω₀ hΩvm hΩvp hsign

end Langlands.Endoscopy.TwistedGL
