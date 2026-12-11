import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionShellValues
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionRootPower
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionExponent
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionWeilLocal

/-! # Bounds for the sections on the shells in the rank-two Weil cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)
open GlobalClassFieldTheory.Reciprocity
open scoped NNReal commutatorElement

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The idele norm of a one-place idele at a finite place in terms of the order. -/
theorem full_placeIdele_of_ord (v : FinitePlace K) (a : (placeCompletion K (.inl v))ˣ) {k : ℤ}
    (hk : FML.ord (placeCompletion K (.inl v)) (a : placeCompletion K (.inl v)) =
      ((k : ℤ) : WithTop ℤ)) :
    ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion (.inl v) a) : ℝ≥0) : ℝ) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  rw [kpPlaceIdeleInclusion_inl, IdeleAbsoluteValue.coe_full_finiteIdeleInclusion]
  exact ((finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero (map_zero _) _).trans
    (norm_of_ord_eq v hk)

variable {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs

include hcoeff in
/-- **The section at a coroot word.** Outside `S`, the section at the coroot word of `β` has
absolute value at most `|β|^{σ(φ)}`. -/
theorem norm_section_coroot_le (S : Finset (FinitePlace K))
    (L : KPRankTwoWhittakerLevels (D) S)
    (hB : kpRankTwoWhittakerAdelicTorus (D) S ≤ borelPreimage (kpNumberFieldAdelicProjection (D)))
    (ωStar : kpRankTwoWhittakerAdelicTorus (D) S →* ℂˣ) (ε : rootsOfUnity n K →* ℂˣ)
    (F : ∀ v : NumberFieldPlace K, ((D).localCocycle v).Extension → ℂ)
    (hε : ∀ (a : rootsOfUnity n K)
      (h : inl (D).cocycle a ∈ kpRankTwoWhittakerAdelicTorus (D) S), ωStar ⟨_, h⟩ = ε a)
    (hFtorus : ∀ (v : FinitePlace K) (x g : ((D).localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalTorus (D) S (.inl v) →
        F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight (D) S hB ωStar (.inl v) x * F (.inl v) g)
    (hFright : ∀ v : FinitePlace K, IsRightInvariantUnder
      (KPRankTwoWhittakerLevels.localLevel (D) L v) (F (.inl v)))
    (hL : IsTrivialOnKPRankTwoWhittakerLevels (D) L ωStar) (hεinj : Function.Injective ε)
    (hF1 : ∀ v : FinitePlace K, v ∉ S → F (.inl v) 1 = 1)
    {ω : kpPowerCenterPreimage (D) 0 →* ℂˣ}
    (hle : kpPowerCenterPreimage (D) 0 ≤ kpRankTwoWhittakerAdelicTorus (D) S)
    (hext : ∀ m : kpPowerCenterPreimage (D) 0, ωStar ⟨m, hle m.2⟩ = ω m)
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter (D) 0 ω 0 1 χ)
    (φ : KPGaussSeriesCharacter K S n) (hφ : IsRootPowerRelation φ χ) {σφ : ℝ}
    (hσ : φ.HasAbsoluteExponent σφ) {v : FinitePlace K} (hv : v ∉ S)
    (β : (placeCompletion K (.inl v))ˣ) {k : ℤ}
    (hk : FML.ord (placeCompletion K (.inl v)) (β : placeCompletion K (.inl v)) =
      ((k : ℤ) : WithTop ℤ)) :
    ‖F (.inl v) (coroot hζ hc ρ hJ s hs (.inl v) β)‖ ≤
      ((Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) ^ σφ := by
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  set m := coroot hζ hc ρ hJ s hs (.inl v) β
  set N := (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) with hNdef
  have hq : (1 : ℝ) < Ideal.absNorm v.asIdeal := one_lt_absNorm v
  have hNpos : 0 < N := zpow_pos (zero_lt_one.trans hq) _
  have hproj : projection ((D).localCocycle (.inl v)) m = diagonalMatrixUnits _ ![β, β⁻¹] :=
    projection_coroot _ n hn hA β
  by_cases hm : m ∈ kpRankTwoWhittakerLocalTorus (D) S (.inl v)
  · rw [section_of_mem_torus (D) S hB ωStar F hFtorus hF1 hv hm]
    apply le_of_eq
    have hmn : m ^ n ∈ kpRankTwoWhittakerLocalTorus (D) S (.inl v) := pow_mem hm n
    have hpow : kpRankTwoWhittakerLocalWeight (D) S hB ωStar (.inl v) (m ^ n) =
        kpRankTwoWhittakerLocalWeight (D) S hB ωStar (.inl v) m ^ n := by
      rw [weight_of_mem (D) S hB ωStar hmn, weight_of_mem (D) S hB ωStar hm,
        ← Units.val_pow_eq_pow_val, ← map_pow]
      rfl
    have hproj' : projection ((D).localCocycle (.inl v))
        (m ^ n * (coroot hζ hc ρ hJ s hs (.inl v) (β ^ n))⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hproj, projection_coroot _ n hn hA (β ^ n), ← map_pow,
        ← map_inv, ← map_mul]
      rw [show ![β, β⁻¹] ^ n * (![β ^ n, (β ^ n)⁻¹])⁻¹ = 1 by
        funext i
        fin_cases i <;> simp [inv_pow]]
      exact map_one _
    have hx := eq_inl_left_of_projection _ hproj'
    set ξ := (m ^ n * (coroot hζ hc ρ hJ s hs (.inl v) (β ^ n))⁻¹).left
    have hmeq : m ^ n = inl _ ξ * coroot hζ hc ρ hJ s hs (.inl v) (β ^ n) := by
      rw [← hx]
      group
    have hval := weight_coroot_pow hζ hc ρ hJ s hs hcoeff S hB ωStar hle hext hχ (.inl v) β
    rw [hmeq, weight_mul_of_mem_left (D) S hB ωStar (inl_mem_localTorus (D) S _ ξ),
      weight_inl (D) S hB ωStar ε hε, hval] at hpow
    have hnorm := congrArg norm hpow
    rw [norm_pow, norm_mul, norm_mul, norm_ε_eq_one ε, one_mul,
      norm_onIdeles_eq φ hφ hσ, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg _), full_placeIdele_of_ord v β hk] at hnorm
    rw [← hNdef] at hnorm
    have hrhs : N ^ ((n : ℝ) * (σφ - 1)) * N ^ n = (N ^ σφ) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hNpos, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      congr 1
      ring
    rw [hrhs] at hnorm
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hNpos.le _) (NeZero.ne n)).mp
      hnorm.symm
  · rw [section_eq_zero_of_separating (D) S L hB ωStar ε F hε hFtorus hFright hL hεinj hv
      (exists_separating hζ hc ρ hJ s hs hcoeff S L.tameAway hv hproj hm), norm_zero]
    exact Real.rpow_nonneg hNpos.le _

include hcoeff in
/-- **The sections on the shells for `g = ζ f(c)⁻¹`.** For `z` of order `-j`, the section at
`ζ f(c)⁻¹ W(-z⁻¹) w₀` has absolute value at most `(q^{-(j - ord c)})^{σ(φ)}`. -/
theorem norm_section_weyl_le (S : Finset (FinitePlace K))
    (L : KPRankTwoWhittakerLevels (D) S)
    (hB : kpRankTwoWhittakerAdelicTorus (D) S ≤ borelPreimage (kpNumberFieldAdelicProjection (D)))
    (ωStar : kpRankTwoWhittakerAdelicTorus (D) S →* ℂˣ) (ε : rootsOfUnity n K →* ℂˣ)
    (F : ∀ v : NumberFieldPlace K, ((D).localCocycle v).Extension → ℂ)
    (hε : ∀ (a : rootsOfUnity n K)
      (h : inl (D).cocycle a ∈ kpRankTwoWhittakerAdelicTorus (D) S), ωStar ⟨_, h⟩ = ε a)
    (hFtorus : ∀ (v : FinitePlace K) (x g : ((D).localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalTorus (D) S (.inl v) →
        F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight (D) S hB ωStar (.inl v) x * F (.inl v) g)
    (hFright : ∀ v : FinitePlace K, IsRightInvariantUnder
      (KPRankTwoWhittakerLevels.localLevel (D) L v) (F (.inl v)))
    (u : ∀ v : FinitePlace K,
      Multiplicative (placeCompletion K (.inl v)) →* ((D).localCocycle (.inl v)).Extension)
    (hu : ∀ v x, projection ((D).localCocycle (.inl v)) (u v x) =
      transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
    (w₀ : ∀ v : FinitePlace K, ((D).localCocycle (.inl v)).Extension)
    (hw₀ : ∀ v, projection ((D).localCocycle (.inl v)) (w₀ v) =
      GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)
    (hL : IsTrivialOnKPRankTwoWhittakerLevels (D) L ωStar) (hεinj : Function.Injective ε)
    (hF1 : ∀ v : FinitePlace K, v ∉ S → F (.inl v) 1 = 1)
    {ω : kpPowerCenterPreimage (D) 0 →* ℂˣ}
    (hle : kpPowerCenterPreimage (D) 0 ≤ kpRankTwoWhittakerAdelicTorus (D) S)
    (hext : ∀ m : kpPowerCenterPreimage (D) 0, ωStar ⟨m, hle m.2⟩ = ω m)
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter (D) 0 ω 0 1 χ)
    (φ : KPGaussSeriesCharacter K S n) (hφ : IsRootPowerRelation φ χ) {σφ : ℝ}
    (hσ : φ.HasAbsoluteExponent σφ) {v : FinitePlace K} (hv : v ∉ S)
    (hw₀L : w₀ v ∈ (D).liftedLevel (.inl v)) (ζ : rootsOfUnity n K)
    (c : (placeCompletion K (.inl v))ˣ) {e₀ : ℤ}
    (hcord : FML.ord (placeCompletion K (.inl v)) (c : placeCompletion K (.inl v)) =
      ((e₀ : ℤ) : WithTop ℤ))
    (j : ℕ) (z : (placeCompletion K (.inl v))ˣ)
    (hz : FML.ord (placeCompletion K (.inl v)) (z : placeCompletion K (.inl v)) =
      ((-(j : ℤ) : ℤ) : WithTop ℤ)) :
    ‖F (.inl v) (inl _ ζ * (diagLift ((D).localCocycle (.inl v)) n c)⁻¹ *
      (weylWord ((D).localCocycle (.inl v)) n (-z⁻¹) * w₀ v))‖ ≤
      ((Ideal.absNorm v.asIdeal : ℝ) ^ (-((j : ℤ) - e₀))) ^ σφ := by
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  set πu := Units.mk0 (LocalField.uniformizer (placeCompletion K (.inl v)))
    (LocalField.uniformizer_ne_zero _)
  set β := πu ^ ((j : ℤ) - e₀)
  have hβ : FML.ord (placeCompletion K (.inl v)) (β : placeCompletion K (.inl v)) =
      (((j : ℤ) - e₀ : ℤ) : WithTop ℤ) := by
    rw [Units.val_zpow_eq_zpow_val]
    exact ord_uniformizer_zpow _
  set b := (c * β) * z
  have hb : b ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units := by
    refine (mem_units_iff_ord' v b).mpr ?_
    rw [Units.val_mul, Units.val_mul, FML.ord_mul, FML.ord_mul, hcord, hβ, hz, ← WithTop.coe_add,
      ← WithTop.coe_add]
    congr 1
    ring
  have hg : projection ((D).localCocycle (.inl v))
      (inl _ ζ * (diagLift ((D).localCocycle (.inl v)) n c)⁻¹) = diagonalMatrixUnits _ ![c⁻¹, c] := by
    rw [map_mul, map_inv, projection_diagLift _ n hn hA]
    rw [show projection ((D).localCocycle (.inl v)) (inl _ ζ) = 1 from rfl, one_mul, ← map_inv]
    congr 1
    funext i
    fin_cases i <;> simp
  have hzeq : z = (c * β)⁻¹ * b := by
    simp only [b]
    group
  rw [hzeq, norm_section_weyl_shift (D) S L hB ωStar ε F hε hFtorus hFright u hu w₀ hw₀ hL hv hw₀L
    hg (c * β)⁻¹ hb, inv_inv, norm_section_diagLift_weyl (D) S L hB ωStar ε F hε hFtorus hFright w₀
    hv hw₀L ζ c β]
  exact norm_section_coroot_le hζ hc ρ hJ s hs hcoeff S L hB ωStar ε F hε hFtorus hFright hL hεinj
    hF1 hle hext hχ φ hφ hσ hv β hβ

include hcoeff in
/-- **Integrability on the shells for `g = ζ f(c)⁻¹`.** For `σ(φ) > 1` the shell integrals of
the absolute value of `x ↦ F(ζ f(c)⁻¹ w₀ u(x r))` are summable. -/
theorem summable_shell_norm_diagLift (S : Finset (FinitePlace K))
    (L : KPRankTwoWhittakerLevels (D) S)
    (hB : kpRankTwoWhittakerAdelicTorus (D) S ≤ borelPreimage (kpNumberFieldAdelicProjection (D)))
    (ωStar : kpRankTwoWhittakerAdelicTorus (D) S →* ℂˣ) (ε : rootsOfUnity n K →* ℂˣ)
    (F : ∀ v : NumberFieldPlace K, ((D).localCocycle v).Extension → ℂ)
    (hε : ∀ (a : rootsOfUnity n K)
      (h : inl (D).cocycle a ∈ kpRankTwoWhittakerAdelicTorus (D) S), ωStar ⟨_, h⟩ = ε a)
    (hFtorus : ∀ (v : FinitePlace K) (x g : ((D).localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalTorus (D) S (.inl v) →
        F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight (D) S hB ωStar (.inl v) x * F (.inl v) g)
    (hFright : ∀ v : FinitePlace K, IsRightInvariantUnder
      (KPRankTwoWhittakerLevels.localLevel (D) L v) (F (.inl v)))
    (u : ∀ v : FinitePlace K,
      Multiplicative (placeCompletion K (.inl v)) →* ((D).localCocycle (.inl v)).Extension)
    (hu : ∀ v x, projection ((D).localCocycle (.inl v)) (u v x) =
      transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
    (w₀ : ∀ v : FinitePlace K, ((D).localCocycle (.inl v)).Extension)
    (hw₀ : ∀ v, projection ((D).localCocycle (.inl v)) (w₀ v) =
      GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)
    (hL : IsTrivialOnKPRankTwoWhittakerLevels (D) L ωStar) (hεinj : Function.Injective ε)
    (hF1 : ∀ v : FinitePlace K, v ∉ S → F (.inl v) 1 = 1)
    {ω : kpPowerCenterPreimage (D) 0 →* ℂˣ}
    (hle : kpPowerCenterPreimage (D) 0 ≤ kpRankTwoWhittakerAdelicTorus (D) S)
    (hext : ∀ m : kpPowerCenterPreimage (D) 0, ωStar ⟨m, hle m.2⟩ = ω m)
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter (D) 0 ω 0 1 χ)
    (φ : KPGaussSeriesCharacter K S n) (hφ : IsRootPowerRelation φ χ) {σφ : ℝ}
    (hσ : φ.HasAbsoluteExponent σφ) {v : FinitePlace K} (hv : v ∉ S)
    (hw₀L : w₀ v ∈ (D).liftedLevel (.inl v)) (ζ : rootsOfUnity n K)
    (c : (placeCompletion K (.inl v))ˣ) {e₀ : ℤ}
    (hcord : FML.ord (placeCompletion K (.inl v)) (c : placeCompletion K (.inl v)) =
      ((e₀ : ℤ) : WithTop ℤ))
    (hσ1 : 1 < σφ) (hFunip : ∀ v x g, F (.inl v) (u v x * g) = F (.inl v) g)
    [MeasurableSpace (placeCompletion K (.inl v))] [BorelSpace (placeCompletion K (.inl v))]
    (μ : Measure (placeCompletion K (.inl v))) [μ.IsAddHaarMeasure]
    {r : placeCompletion K (.inl v)} {l : ℤ}
    (hr : FML.ord (placeCompletion K (.inl v)) r = ((-l : ℤ) : WithTop ℤ)) :
    Summable fun m : ℕ => ∫ x in ordShell (l - 1 - m),
      ‖F (.inl v) (inl _ ζ * (diagLift ((D).localCocycle (.inl v)) n c)⁻¹ * w₀ v *
        u v (Multiplicative.ofAdd (x * r)))‖ ∂μ := by
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  have hg : projection ((D).localCocycle (.inl v))
      (inl _ ζ * (diagLift ((D).localCocycle (.inl v)) n c)⁻¹) = diagonalMatrixUnits _ ![c⁻¹, c] := by
    rw [map_mul, map_inv, projection_diagLift _ n hn hA]
    rw [show projection ((D).localCocycle (.inl v)) (inl _ ζ) = 1 from rfl, one_mul, ← map_inv]
    congr 1
    funext i
    fin_cases i <;> simp
  set q := (Ideal.absNorm v.asIdeal : ℝ) with hqdef
  have hq : 1 < q := one_lt_absNorm v
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hres : (LocalField.residueCardinality (placeCompletion K (.inl v)) : ℝ) = q := by
    rw [hqdef]
    exact_mod_cast residueCardinality_eq v
  refine summable_shell_norm (D) S L F hFright u hu w₀ hw₀ hFunip hv μ hg hr
    (fun j => (q ^ (-((j : ℤ) - e₀))) ^ σφ) (fun j => Real.rpow_nonneg (zpow_pos hq0 _).le _)
    (fun j _ z hz => norm_section_weyl_le hζ hc ρ hJ s hs hcoeff S L hB ωStar ε F hε hFtorus
      hFright u hu w₀ hw₀ hL hεinj hF1 hle hext hχ φ hφ hσ hv hw₀L ζ c hcord j z hz) ?_
  rw [hres]
  have heq : ∀ j : ℕ, q ^ j * (q ^ (-((j : ℤ) - e₀))) ^ σφ =
      q ^ ((e₀ : ℝ) * σφ) * (q ^ (1 - σφ)) ^ j := by
    intro j
    rw [← Real.rpow_intCast, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast,
      ← Real.rpow_natCast (q ^ (1 - σφ)), ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0,
      ← Real.rpow_add hq0]
    congr 1
    push_cast
    ring
  simp_rw [heq]
  refine Summable.mul_left _ (summable_geometric_of_lt_one (Real.rpow_nonneg hq0.le _) ?_)
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
