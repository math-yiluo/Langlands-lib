import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Topology.ComplexCharacterExtension

/-! # Local central characters for matching by central averages -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar scalarEmbedding)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_injective projection sectionMap)

attribute [local instance] trivialCoefficientAction

/-- Extend a character prescribed on a generating family of a subgroup, provided
that it kills the relations. -/
theorem exists_complex_character_of_ker_le {D Z : Type*} [CommGroup D] [CommGroup Z]
    (j : D →* Z) (χ : D →* ℂˣ) (h : j.ker ≤ χ.ker) :
    ∃ η : Z →* ℂˣ, ∀ d, η (j d) = χ d := by
  obtain ⟨η, hη⟩ := Langlands.Topology.exists_complex_character_extension
    (QuotientGroup.kerLift j) (QuotientGroup.kerLift_injective j)
    (QuotientGroup.lift j.ker χ h)
  exact ⟨η, fun d => DFunLike.congr_fun hη (QuotientGroup.mk d)⟩

section Local

variable {F A : Type*} [Field F] [CommGroup A] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hA : ∀ a : A, a ^ n = 1)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- The coefficient and the section at the scalar `n`-th power, multiplied in the
center of the cover. The character constraints in central matching prescribe
its pullback along this homomorphism. -/
def coefficientScalarPower : A × Fˣ →* Subgroup.center σ.Extension where
  toFun p := ⟨inl σ p.1 * scalarPowerLift σ n p.2,
    (Subgroup.center _).mul_mem (σ.inl_mem_center _) (scalarPowerLift_mem_center σ n hA _)⟩
  map_one' := by
    apply Subtype.ext
    change inl σ 1 * sectionMap σ (scalar ((1 : Fˣ) ^ n)) = 1
    rw [one_pow, map_one, map_one, one_mul]
    rfl
  map_mul' p q := by
    have hpow (a b : Fˣ) : scalarPowerLift σ n (a * b) =
        scalarPowerLift σ n a * scalarPowerLift σ n b := by
      have hd : σ (scalar (a ^ n), scalar (b ^ n)) = 1 := by
        change σ (diagonalUnits ((fun _ : Fin r => a) ^ n),
          diagonalUnits ((fun _ : Fin r => b) ^ n)) = 1
        rw [hσ, map_pow, hA]
      rw [scalarPowerLift, mul_pow, map_mul, scalarPowerLift, scalarPowerLift,
        NormalizedTwoCocycle.Extension.sectionMap_mul, hd, map_one, one_mul]
    apply Subtype.ext
    change inl σ (p.1 * q.1) * scalarPowerLift σ n (p.2 * q.2) =
      (inl σ p.1 * scalarPowerLift σ n p.2) * (inl σ q.1 * scalarPowerLift σ n q.2)
    rw [map_mul, hpow]
    have h : Commute (inl σ q.1) (scalarPowerLift σ n p.2) :=
      Subgroup.mem_center_iff.mp (scalarPowerLift_mem_center σ n hA _) _
    exact h.mul_mul_mul_comm _ _

private theorem lift_one (z : Fˣ) (hz : z ^ n = 1) : scalarPowerLift σ n z = 1 := by
    rw [scalarPowerLift, hz, map_one]
    rfl

include hσ hA in
private theorem compatible_ker (hr : 0 < r) (ε : A →* ℂˣ) (ω : Fˣ →* ℂˣ)
    (hω : ∀ ζ : rootsOfUnity n F, ω (ζ : Fˣ) = 1) :
    (coefficientScalarPower σ H c hA hσ).ker ≤ (ε.coprod ω).ker := by
    rintro ⟨a, z⟩ hp
    have h : inl σ a * scalarPowerLift σ n z = 1 :=
      congrArg (fun t : Subgroup.center σ.Extension => t.val) (MonoidHom.mem_ker.mp hp)
    have hz : z ^ n = 1 := by
      apply (scalarEmbedding (R := F) hr).injective
      change scalar (z ^ n) = scalar (n := r) (1 : Fˣ)
      simpa only [map_mul, NormalizedTwoCocycle.Extension.projection_inl, one_mul,
        projection_scalarPowerLift, map_one] using congrArg (projection σ) h
    have ha : a = 1 := by
      apply inl_injective σ
      simpa only [lift_one σ z hz, mul_one, map_one] using h
    change ε a * ω z = 1
    rw [ha, map_one, one_mul]
    exact hω ⟨z, (mem_rootsOfUnity n _).mpr hz⟩

include hσ hA in
theorem exists_compatible_centerCharacter_iff (hr : 0 < r) (ε : A →* ℂˣ) (ω : Fˣ →* ℂˣ) :
    (∃ η : Subgroup.center σ.Extension →* ℂˣ,
      (∀ a, η ⟨inl σ a, σ.inl_mem_center a⟩ = ε a) ∧
      ∀ (z : Fˣ) (h : scalarPowerLift σ n z ∈ Subgroup.center σ.Extension), η ⟨_, h⟩ = ω z) ↔
    ∀ ζ : rootsOfUnity n F, ω (ζ : Fˣ) = 1 := by
  constructor
  · rintro ⟨η, -, hη⟩ ζ
    rw [← hη ζ (scalarPowerLift_mem_center σ n hA _)]
    exact (congrArg η (show (⟨scalarPowerLift σ n ζ, scalarPowerLift_mem_center σ n hA _⟩ :
      Subgroup.center σ.Extension) = 1 from Subtype.ext (lift_one σ _
        ((mem_rootsOfUnity n _).mp ζ.property)))).trans (map_one η)
  intro hω
  let j := coefficientScalarPower σ H c hA hσ
  let χ := ε.coprod ω
  have hker : j.ker ≤ χ.ker := compatible_ker σ H c hA hσ hr ε ω hω
  let _ : CommGroup (Subgroup.center σ.Extension) :=
    { (inferInstance : Group (Subgroup.center σ.Extension)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  obtain ⟨η, hη⟩ := exists_complex_character_of_ker_le j χ hker
  refine ⟨η, ?_, ?_⟩
  · intro a
    have e : j (a, 1) = ⟨inl σ a, σ.inl_mem_center a⟩ := by
      apply Subtype.ext
      change inl σ a * scalarPowerLift σ n 1 = inl σ a
      rw [lift_one σ _ (one_pow n), mul_one]
    rw [← e, hη]
    change ε a * ω 1 = ε a
    rw [map_one, mul_one]
  · intro z hz
    have e : j (1, z) = ⟨_, hz⟩ := by
      apply Subtype.ext
      change inl σ 1 * scalarPowerLift σ n z = scalarPowerLift σ n z
      rw [map_one, one_mul]
    rw [← e, hη]
    change ε 1 * ω z = ω z
    rw [map_one, one_mul]

end Local

section FinitePlace

open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity MeasureTheory

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (c : ℤ)
    (hc : ∀ w : NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K w)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K w)))
    (ρ : ∀ w : NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K w)).ker →* rootsOfUnity n K)
    (hcoeff : ∀ (w : NumberFieldPlace K) (α : TypeARoot (r + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σᵥ" => kpFinitePlaceTwistedCocycle hζ v c hc ρ
local notation "κᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

include hcoeff in
theorem exists_kpFinitePlace_compatible_centerCharacter (hr : 0 < r)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : Fᵥˣ →* ℂˣ) (hω : ∀ ζ : rootsOfUnity n Fᵥ, ω (ζ : Fᵥˣ) = 1) :
    ∃ η : Subgroup.center (σᵥ).Extension →* ℂˣ,
      (∀ a, η ⟨inl σᵥ a, (σᵥ).inl_mem_center a⟩ = (kpFinitePlaceCoefficientCharacter hζ v ε hε).val a) ∧
      ∀ (z : Fᵥˣ) (h : scalarPowerLift σᵥ n z ∈ Subgroup.center (σᵥ).Extension), η ⟨_, h⟩ = ω z := by
  have hd (t u : Fin r → Fᵥˣ) : σᵥ (diagonalUnits t, diagonalUnits u) = torusPairing Hᵥ c t u :=
    (kpFinitePlaceTwistedCocycle_apply hζ v c hc ρ _ _).trans
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v t u)
  exact (exists_compatible_centerCharacter_iff σᵥ Hᵥ c (kpFinitePlace_rootsOfUnity_pow v)
    hd hr (kpFinitePlaceCoefficientCharacter hζ v ε hε).val ω).mpr hω

include hcoeff in
/-- The same central character can be used for every matching pair and every
regular power at a given finite place. -/
theorem exists_kpFinitePlace_centerCharacter_matching (hr : 0 < r)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : Fᵥˣ →* ℂˣ) (hω : ∀ ζ : rootsOfUnity n Fᵥ, ω (ζ : Fᵥˣ) = 1)
    [MeasurableSpace Fᵥˣ] [MeasurableSpace (Subgroup.center (σᵥ).Extension)] :
    ∃ η : Subgroup.center (σᵥ).Extension →* ℂˣ,
      (∀ a, η ⟨inl σᵥ a, (σᵥ).inl_mem_center a⟩ = (kpFinitePlaceCoefficientCharacter hζ v ε hε).val a) ∧
      (∀ (z : Fᵥˣ) (h : scalarPowerLift σᵥ n z ∈ Subgroup.center (σᵥ).Extension), η ⟨_, h⟩ = ω z) ∧
      ∀ (μZ : Measure Fᵥˣ) (μZt : Measure (Subgroup.center (σᵥ).Extension))
        (f : GeneralLinear r Fᵥ → ℂ) (ft : (σᵥ).Extension → ℂ),
        AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c
          (kpFinitePlaceCoefficientCharacter hζ v ε hε) μZ μZt ω f ft →
        ∀ x : GeneralLinear r Fᵥ, JacquetLanglands.IsRegularSemisimple (x ^ n) →
          KPHeckeIntegralIdentity σᵥ (glCentralAverage μZ ω f) (centerAverage μZt η ft) x
            (kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c x) := by
  obtain ⟨η, hη, he⟩ :=
    exists_kpFinitePlace_compatible_centerCharacter hζ v c hc ρ hcoeff hr ε hε ω hω
  exact ⟨η, hη, he, fun _ _ _ _ h => h η hη he⟩

end FinitePlace

end Langlands.KazhdanPatterson
