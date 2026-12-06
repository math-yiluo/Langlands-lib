import Langlands.Covering.KazhdanPatterson.KPAdelicLocalCenter
import Langlands.Global.CompletionPadic
import Langlands.LocalFactor.Abelian.Padic

/-! # The finite Tate factor of a KP power-coroot character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField IsDedekindDomain Langlands.Global ValuativeRel KTheory
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (IsUniformizingElement)
open LocalFactor.PadicAbelian (lFactor lFactorAt spectralVariable uniformizerUnit uniformizerUnit_coe)
open scoped WithZero

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] (v : Langlands.Global.FinitePlace K)

local notation "E" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "T" => CompletionPadic.topologicalData v
local notation "e" => finitePlaceCompletionRingEquiv v

private theorem finitePlace_valuation_equiv :
    (valuation E).IsEquiv ((T).discreteValuation.comap (e).toRingHom) := by
  apply Valuation.isEquiv_of_val_le_one
  intro x
  change valuation E x ≤ 1 ↔ (T).discreteValuation (e x) ≤ 1
  calc
    _ ↔ ‖x‖ ≤ 1 := by
      rw [← Valuation.vle_one_iff (valuation E), finitePlaceCompletion_vle_iff, norm_one]
    _ ↔ e x ∈ v.adicCompletionIntegers K :=
      ((finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
        (finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x)).symm
    _ ↔ _ := by
      rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
        ← (T).mem_integers_iff_discreteValuation_le_one]
      let _ := (T).valuativeRel
      change Valued.v (e x) ≤ 1 ↔ valuation (FiniteCompletion K v) (e x) ≤ 1
      rw [← Valuation.vle_one_iff (valuation (FiniteCompletion K v)),
        CompletionPadic.topologicalData_vle, map_one]

/-- The unit of the Hilbert-symbol completion corresponding to the chosen uniformizer
of the completion used in the finite Hecke factor. -/
def kpFiniteUniformizer : Eˣ :=
  Units.map (e).symm.toMonoidHom (uniformizerUnit T)

@[simp]
theorem kpFiniteUniformizer_map :
    Units.map (e).toMonoidHom (kpFiniteUniformizer v) = uniformizerUnit T := by
  apply Units.ext
  exact (e).apply_symm_apply _

/-- The transported unit is a uniformizer for the valuation on the Hilbert-symbol
completion. -/
theorem kpFiniteUniformizer_isUniformizingElement :
    IsUniformizingElement (valuation E) (kpFiniteUniformizer v) := by
  let w := (T).discreteValuation.comap (e).toRingHom
  have hv := finitePlace_valuation_equiv v
  have hπ : e ((kpFiniteUniformizer v : Eˣ) : E) = (uniformizerUnit T : FiniteCompletion K v) :=
    congrArg Units.val (kpFiniteUniformizer_map v)
  have hw : w (kpFiniteUniformizer v : E) = WithZero.exp (-1) := by
    change (T).discreteValuation (e (kpFiniteUniformizer v : E)) = _
    rw [hπ, uniformizerUnit_coe, (T).discreteValuation_uniformizer]
  refine ⟨?_, ?_⟩
  · rw [← (valuation E).map_one, hv.lt_iff_lt, w.map_one, hw]
    exact WithZero.exp_lt_one_iff.mpr (by decide)
  · intro x hx
    let m := WithZero.log (w x)
    refine ⟨-m, ?_⟩
    rw [← map_zpow₀, hv.eq_iff, map_zpow₀, hw, ← WithZero.exp_zsmul]
    change w x = WithZero.exp ((-m : ℤ) * (-1))
    rw [neg_mul_neg, mul_one]
    exact (WithZero.exp_log ((map_ne_zero w).mpr hx)).symm

private theorem mem_unitGroup_iff_finiteCompletion (a : Eˣ) :
    a ∈ FML.unitGroup E ↔ (T).discreteValuation (e (a : E)) = 1 :=
  (Valuation.mem_unitGroup_iff E (valuation E) a).trans
    (finitePlace_valuation_equiv v).eq_one_iff_eq_one

/-- The reciprocal finite Tate factor at zero agrees with the KP inverse Tate
factor on the transported finite Hecke component. The equality uses the
totalized inverse, including at a zero of the Euler denominator. -/
theorem kpInverseTateFactor_finiteCompletion (χ : HeckeCharacter K) :
    kpInverseTateFactor (kpFiniteUniformizer v)
      ((χ.finiteComponent v).toMonoidHom.comp (Units.map (e).toMonoidHom)) =
    (lFactor T (χ.finiteComponent v) 0)⁻¹ := by
  classical
  let f := Units.mapEquiv (e).toMulEquiv
  let χv : @HarmonicAnalysis.Quasicharacter (CompletionPadic.padicField v).Carrier _
      (T).topology := χ.finiteComponent v
  have hconductor :
      (∀ a ∈ FML.unitGroup E, χv (f a) = 1) ↔
      (T).multiplicativeConductor χv = 0 := by
    rw [(T).multiplicativeConductor_eq_zero_iff χv]
    constructor
    · intro h b hb
      obtain ⟨a, rfl⟩ := f.surjective b
      exact h a ((mem_unitGroup_iff_finiteCompletion v a).mpr hb)
    · intro h a ha
      exact h (f a) ((mem_unitGroup_iff_finiteCompletion v a).mp ha)
  unfold kpInverseTateFactor lFactor
  change (if ∀ a ∈ FML.unitGroup E, χv (f a) = 1 then
    1 - (χv (Units.map (e).toMonoidHom (kpFiniteUniformizer v)) : ℂ) else 1) =
    (lFactorAt T (uniformizerUnit T) χv ((T).multiplicativeConductor χv) 0)⁻¹
  unfold lFactorAt
  rw [hconductor, kpFiniteUniformizer_map]
  simp only [apply_ite (fun z : ℂ => z⁻¹), spectralVariable, neg_zero, zero_mul,
    Complex.exp_zero, mul_one, inv_inv, inv_one]

namespace WeilHilbertSymbol

attribute [local instance] trivialCoefficientAction

variable {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K q)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K q)))
  (ρ : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K q)).ker →* rootsOfUnity n K)
  {J : ∀ q : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)

variable [∀ q, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel q :
      Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (NormalizedTwoCocycle.Extension.projection
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q)))
  (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
    (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ)
  (ω : kpPowerCenterPreimage (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c →* ℂˣ)
  (hω : IsKPEisensteinCharacter (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c σ ε ω)

/-- The reciprocal finite Tate factor of the global power-coroot character
is the KP inverse Tate factor of the restricted inducing character. -/
theorem kpNumberFieldFiniteCenterCharacter_inverseTateFactor {i j : Fin r} (hij : i ≠ j) :
    kpInverseTateFactor (kpFiniteUniformizer v)
      (kpRootPowerCharacter (F := placeCompletion K (.inl v))
        (kpNumberFieldLocalBruhatCocycle hζ c hc ρ (.inl v))
        (kpNumberFieldPlacePairing hζ (.inl v)) c n
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
        (kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff (.inl v))
        (kpNumberFieldFiniteCenterCharacter hζ c hc ρ hJ s hs hcoeff ω v) i j) =
    (lFactor T
      ((kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω hij).finiteComponent
        v) 0)⁻¹ := by
  have h := kpNumberFieldFiniteCenterCharacter_rootPower hζ c hc ρ hJ s hs hcoeff hOpen hπ
    σ hσ ε ω hω hij v
  exact (congrArg (kpInverseTateFactor (kpFiniteUniformizer v)) h).trans
    (kpInverseTateFactor_finiteCompletion v _)

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
