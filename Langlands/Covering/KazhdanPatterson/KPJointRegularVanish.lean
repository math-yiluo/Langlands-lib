import Langlands.Covering.KazhdanPatterson.KPJointArchVanish
import Langlands.Covering.KazhdanPatterson.KPJointEllipticRoots
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology

/-! # Vanishing of the ordinary geometric term from the infinite factor -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial GeneralLinearGroupPoints
open scoped Classical CompactlySupported
open private normalize_conj from Langlands.Covering.KazhdanPatterson.KPTraceRestrictedOrbit
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K
local notation "G" => AdelicGL K 2
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "L" => fun w => GeneralLinear 2 (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) 2
local notation "E" => kpAdelicGLEval 2
local notation "hr₂" => (by decide : (2 : ℕ) ≠ 0)

/-- Separation of the infinite tuple from all finite coordinates, on determinant norm one. -/
def HasArchFactor (F : H → ℂ) (a : (∀ v : I, (L) (.inr v)) → ℂ) : Prop :=
  ∃ b : (∀ v : FinitePlace K, (L) (.inl v)) → ℂ, ∀ g : H,
    F g = a (fun v => E (.inr v) g.val) * b (fun v => E (.inl v) g.val)

theorem hasArchFactor_joint (a : (∀ v : I, (L) (.inr v)) → ℂ)
    (f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ) :
    HasArchFactor (kpJointLinearTest a f) a :=
  ⟨fun y => ∏ᶠ v, f v (y v), fun _ => rfl⟩

private local instance : SecondCountableTopology G := (kpTrace_adelic_topology K 2).2.2.1
private local instance : LocallyCompactSpace G := (kpTrace_adelic_topology K 2).2.1
private local instance : T2Space G := (kpTrace_adelic_topology K 2).1
private local instance : T2Space H := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace H := (kpTrace_adelic_topology K 2).2.2.2
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    {μ : Measure (AdelicGL.determinantNormOne K 2)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ}

theorem HasArchFactor.term_zero {F : H → ℂ} (hf : HasArchFactor F a) {x : X}
    (hx : IsRegularSemisimple x) (hz : VanishesOnArchOrbit x a)
    (m : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) : m.term F = 0 := by
  obtain ⟨b,hb⟩ := hf
  let j : I ↪ KTheory.NumberFieldPlace K := ⟨Sum.inr,Sum.inr_injective⟩
  let t := fun w : G => b (fun v => E (.inl v) w)
  rw [TwistedGeometricMeasures.term, twistedOrbitalIntegral]
  apply mul_eq_zero_of_right
  refine (kpJointOrbitProducts.integral_eq j (hr := hr₂) hx (U := fun _ => 0) ?_ m).trans (integral_zero _ _)
  refine ⟨fun q => a fun v => linearOrbit x v (q v), fun _ => 0, fun y => t y.val, ?_, ?_, ?_⟩
  · intro g
    let w := g⁻¹ * (R x).val * g
    have hw : w ∈ H := Subgroup.Normal.conj_mem' (inferInstance : (H).Normal) _ (R x).property g
    let y : H := ⟨w,hw⟩
    have he : (kpTraceNormSplit hr₂).symm w = (1,y) := by
      rw [← show kpTraceNormSplit hr₂ (1,y) = w from kpTraceNormSplit_one _ y,
        ContinuousMulEquiv.symm_apply_apply]
    rw [twistedOrbitFunction_mk, MonoidHom.id_apply, ← normalize_conj, he, hb]
    apply congrArg₂ (· * ·)
    · apply congrArg a
      funext v
      change E (.inr v) (g⁻¹ * AdelicGL.rational K 2 x * g) = _
      rw [map_mul, map_mul, map_inv, kpAdelicGLEval_rational]
      rfl
    · apply congrArg b
      funext v
      exact (kpJointAdelicSplit_snd j w (.inl v) (by rintro ⟨i,h⟩; cases h)).symm
  · intro g
    exact (zero_mul _).symm
  · intro ν hν hi _
    exact (hz ν hν hi).trans (integral_zero _ _).symm

variable {F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ)}

theorem HasArchFactor.ordinaryRegularTerm_zero (hf : HasArchFactor F a) (d : ConjClasses X)
    (hz : ∀ x : X, IsRegularSemisimple x → ConjClasses.mk x = d → VanishesOnArchOrbit x a) :
    ordinaryRegularTerm F μ d = 0 := by
  unfold ordinaryRegularTerm
  split_ifs with h
  · exact hf.term_zero h.choose_spec.1 (hz _ h.choose_spec.1 h.choose_spec.2) _
  · rfl

theorem HasArchFactor.ellipticTerm_zero {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (hf : HasArchFactor F a) {d : ConjClasses X} (hd : d ∈ ellipticSingularRoots F n)
    (hz : ∀ x : X, IsRegularSemisimple x → x.val.trace = 0 → ConjClasses.mk x = d →
      VanishesOnArchOrbit x a) : ordinaryRegularTerm F μ d = 0 := by
  refine hf.ordinaryRegularTerm_zero d (fun x hx hxd => hz x hx ?_ hxd)
  exact trace_eq_zero_of_mem_ellipticSingularRoots hζ (hxd.symm ▸ hd : ConjClasses.mk x ∈ ellipticSingularRoots F n)

end Langlands.KazhdanPatterson.RankTwoMoments
