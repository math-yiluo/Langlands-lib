import Langlands.Representation.NormalizedIntertwining.CocycleJacquetAnalytic
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.CompactChartTranslation
import Langlands.Representation.NormalizedIntertwining.CocycleAnalytic
import Langlands.Representation.Jacquet.CharacterAveraging

/-! # Character averages and analytic Whittaker functionals in the compact model -/

noncomputable section

namespace Langlands.NormalizedIntertwining

set_option autoImplicit false

open GeneralLinear Whittaker Jacquet.Localization
open Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance compactWhittakerTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance compactWhittakerTopologicalGroup (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

variable {n : ℕ} {B : BlockShape n}
  (ρ : Blocks.{uF, uV} (F := F) F.canonicalTopologicalData B)

variable {U : Subgroup (GeneralLinear n F.Carrier)} {χ : U →* ℂˣ}
  (hχ : IsOpen (χ.ker : Set U)) (H : OpenSubgroup U) (hH : IsCompact (H : Set U))

set_option maxHeartbeats 850000 in
private def flatCharacterAverage (s : Fin B.length → ℂ) :
    Module.End ℂ (induced (F := F) T₀ B ρ 0) := by
  let e := extendParameterEquiv ρ 0 s
  let P := characterAverage (ρ := (induced T₀ B ρ s).representation) (N := U) (χ := χ)
    (induced T₀ B ρ s).isSmooth hχ H hH
  exact e.symm.toLinearMap.comp (P.comp e.toLinearMap)

set_option maxHeartbeats 1100000 in
private theorem flatCharacterAverage_chartFormula (v : induced T₀ B ρ 0) :
    ∃ (I : Type uF) (_ : Fintype I) (a : I → ℂ) (g : I → GeneralLinear n F.Carrier),
      ∀ s : Fin B.length → ℂ,
        compactRestriction (T := T₀) (B := B) (π := ρ) (s := 0)
          (flatCharacterAverage ρ hχ H hH s v) =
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
private theorem isEntireFamily_flatCharacterAverage (v : induced T₀ B ρ 0) :
    IsEntireFamily (ι := Fin B.length) (fun s => flatCharacterAverage ρ hχ H hH s v) := by
  classical
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (compactRestriction (π := ρ) (s := 0))
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0))
  obtain ⟨I, _, a, g, he⟩ := flatCharacterAverage_chartFormula ρ hχ H hH v
  have ha (i : I) : IsEntireFamily (fun s : Fin B.length → ℂ =>
      compactChartTranslation ρ (Equiv.refl _) (g i) (parameterPoint T₀ s) (compactRestriction v)) := by
    obtain ⟨m, b, w, hw⟩ := compactChartTranslation_polynomial ρ (Equiv.refl _) (g i)
      (compactRestriction v)
    exact ⟨m, fun j => regularEval T₀ (b j), w, fun j => isEntire_regularEval T₀ (b j),
      fun s => hw ⟨parameterPoint T₀ s, Set.mem_univ _⟩⟩
  have hsum := (IsEntireFamily.sum Finset.univ (fun i _ => (ha i).smul (IsEntire.const (a i)))).map r
  convert hsum using 1
  funext s
  exact (DFunLike.congr_fun hr _).symm.trans (congrArg r (he s))

include hχ in
set_option maxHeartbeats 1500000 in
/-- In the compact model, normalized Whittaker evaluations are entire on an
analytic parameter line when the character quotient is detected by the
functional. The fixed normalizing section has value one at every parameter. -/
theorem analyticAt_flatWhittaker
    (S : ℕ → OpenSubgroup U) (hS : ∀ k, IsCompact (S k : Set U))
    (hmono : Monotone S) (hcover : ∀ u : U, ∃ k, u ∈ S k)
    (s : ℂ → Fin B.length → ℂ) (hs : ∀ z, AnalyticAt ℂ s z)
    (J : ∀ z : ℂ, functionals U χ (induced T₀ B ρ (s z)).representation)
    (hJ : ∀ z : ℂ, LinearMap.ker (J z).val ≤
      relations (induced T₀ B ρ (s z)).representation U χ)
    (b : induced T₀ B ρ 0) (hb : ∀ z, (J z).val (extendParameterEquiv ρ 0 (s z) b) = 1)
    (v : induced T₀ B ρ 0) (z : ℂ) :
    AnalyticAt ℂ (fun y => (J y).val (extendParameterEquiv ρ 0 (s y) v)) z := by
  let L : ℂ → induced T₀ B ρ 0 →ₗ[ℂ] ℂ :=
    fun y => (J y).val.comp (extendParameterEquiv ρ 0 (s y)).toLinearMap
  let P := fun k y => flatCharacterAverage ρ hχ (S k) (hS k) (s y)
  have hLP (k y w) : L y (P k y w) = L y w := by
    change (J y).val (extendParameterEquiv ρ 0 (s y)
      (extendParameterEquiv ρ (s y) 0 (characterAverage
        (induced T₀ B ρ (s y)).isSmooth hχ (S k) (hS k) (extendParameterEquiv ρ 0 (s y) w)))) = _
    have he (x : induced T₀ B ρ (s y)) :
        extendParameterEquiv ρ 0 (s y) (extendParameterEquiv ρ (s y) 0 x) = x :=
      (extendParameterEquiv ρ 0 (s y)).apply_symm_apply x
    rw [he]
    exact functional_characterAverage _ _ _ _ (J y) _
  have hP (k w) (ℓ : induced T₀ B ρ 0 →ₗ[ℂ] ℂ) (y : ℂ) :
      AnalyticAt ℂ (fun x => ℓ (P k x w)) y := by
    obtain ⟨m, c, u, hc, he⟩ :=
      (isEntireFamily_flatCharacterAverage ρ hχ (S k) (hS k) w).map ℓ
    have ha := IsEntire.finsetSum Finset.univ (fun i _ =>
      (hc i).mul (IsEntire.const (u i)))
    have hb' : (fun r => ℓ (flatCharacterAverage ρ hχ (S k) (hS k) r w)) =
        fun r => ∑ i, c i r * u i := funext he
    have hc' : IsEntire (fun r => ℓ (flatCharacterAverage ρ hχ (S k) (hS k) r w)) :=
      hb'.symm ▸ ha
    exact (hc' (s y) (Set.mem_univ _)).comp (hs y)
  have h (y : ℂ) : ∃ k, P k y v = L y v • P k y b := by
    let e := extendParameterEquiv ρ 0 (s y)
    let f := e v - L y v • e b
    have hzero : (J y).val f = 0 := by
      change (J y).val (e v - (J y).val (e v) • e b) = 0
      rw [map_sub, map_smul, smul_eq_mul, hb, mul_one, sub_self]
    obtain ⟨k, hk⟩ := eventually_characterAverage_eq_zero
      (induced T₀ B ρ (s y)).isSmooth hχ S hS hmono hcover (hJ y hzero)
    refine ⟨k, sub_eq_zero.mp ?_⟩
    change P k y v - L y v • P k y b = 0
    rw [← map_smul, ← map_sub]
    change e.symm (characterAverage (induced T₀ B ρ (s y)).isSmooth hχ (S k) (hS k)
      (e (v - L y v • b))) = 0
    have hf : e (v - L y v • b) = f := by rw [map_sub, map_smul]
    rw [hf, hk k le_rfl, map_zero]
  exact analyticAt_functional_of_countable_projections L v b hb P hLP hP h z

/-- A nonzero functional in a one-dimensional Whittaker space detects the
character quotient. An element outside the relations can be separated by
a linear functional vanishing on the relations. -/
theorem functionalKernel_le_relations
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (E : functionals U χ σ ≃ₗ[ℂ] ℂ) (L : functionals U χ σ)
    (hL : L.val ≠ 0) : LinearMap.ker L.val ≤ relations σ U χ := by
  intro v hv
  by_contra hn
  obtain ⟨ℓ, hℓ, hℓv⟩ := LinearMap.exists_extend_of_notMem
    (0 : relations σ U χ →ₗ[ℂ] ℂ) hn 1
  have hvan (w : V) (hw : w ∈ relations σ U χ) : ℓ w = 0 :=
    DFunLike.congr_fun hℓ ⟨w, hw⟩
  let Λ : functionals U χ σ := ⟨ℓ, fun u w => by
    have he := hvan _ (sub_mem_relations σ U χ u w)
    simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using he⟩
  have hEL : E L ≠ 0 := by
    intro h
    have he : L = 0 := E.injective (h.trans (map_zero E).symm)
    exact hL (congrArg Subtype.val he)
  let c := E Λ / E L
  have hc : Λ = c • L := by
    apply E.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hEL]
  have hcv : ℓ v = c • L.val v := congrArg (fun A : functionals U χ σ => A.val v) hc
  rw [hℓv, LinearMap.mem_ker.mp hv, smul_zero] at hcv
  exact one_ne_zero hcv

end Langlands.NormalizedIntertwining
