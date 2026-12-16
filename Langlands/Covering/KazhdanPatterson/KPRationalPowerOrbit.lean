import Langlands.Covering.KazhdanPatterson.KPGenuineOrbitSeparation
import Langlands.Covering.KazhdanPatterson.KPLeviLocalClasses
import Langlands.Covering.KazhdanPatterson.KPLeviCompactClasses
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology
import Langlands.Group.GL.SingleBlock

/-! # Separation of rational power classes on the adelic cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global TraceFormula QuotientIntegration BaseChange KTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl inl_injective)
open scoped CompactlySupported Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} {ι : Type*}

theorem kp_isConj_rational_iff (x y : GeneralLinear r K) :
    IsConj (AdelicGL.rational K r x) (AdelicGL.rational K r y) ↔ IsConj x y := by
  refine ⟨fun h => ?_, (AdelicGL.rational K r).map_isConj⟩
  let v : KTheory.NumberFieldPlace K := Sum.inr (Classical.arbitrary _)
  have he := (kpAdelicGLEval r v).map_isConj h
  rw [kpAdelicGLEval_rational, kpAdelicGLEval_rational] at he
  exact (kp_isConj_map_iff (placeCompletion K v) x y).mp he

variable (B : BlockShape r)
local notation "L" => B.leviEmbedding K

omit [NumberField K] in
theorem KPLeviClass.eq_of_singleBlock (hB : B.length = 1) {x y : B.Levi K}
    (h : IsConj (L x) (L y)) : KPLeviClass.mk B x = KPLeviClass.mk B y := by
  obtain ⟨z, hz⟩ := isConj_iff.mp h
  obtain ⟨w, rfl⟩ := B.singleBlock_leviEmbedding_surjective hB K z
  have hw : w * x * w⁻¹ = y := B.leviEmbedding_injective K (by rw [map_mul, map_mul, map_inv, hz])
  exact funext fun i => ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨w i, congrFun hw i⟩)

namespace KPTraceCoverData
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c)
local notation "E" => C.datum.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "κ" => inl C.datum.cocycle
local notation "T" => fun x : B.Levi K => C.rationalLift (L (x ^ n))

/-- For one block the lifts of pairwise nonconjugate rational powers form a
locally finite family of good orbits. -/
theorem powerOrbitFamily (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (hB : B.length = 1)
    (x : ι → B.Levi K) (hx : Function.Injective fun i => KPLeviClass.mk B (x i ^ n)) :
    letI := C.topology
    letI := C.datum.adelicTopology
    KPGenuineOrbitFamily P κ (fun i => (T) (x i)) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  have hp (i) : P ((T) (x i)) = AdelicGL.rational K r (L (x i ^ n)) :=
    WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor _
  refine ⟨inl_injective _, kpNumberFieldAdelicProjection_inl _, ?_, ?_, ?_⟩
  · intro i
    exact (C.good_iff_pow hr h1 _).mpr ⟨L (x i), (map_pow L (x i) n).symm⟩
  · intro i j hij
    rw [hp, hp, kp_isConj_rational_iff] at hij
    exact hx (KPLeviClass.eq_of_singleBlock B hB hij)
  · intro Ω hΩ
    have hc := kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj
    have hfin := KPLeviClass.finite_ambientSupport B (hΩ.image hc)
    apply (hfin.preimage hx.injOn).subset
    rintro i ⟨g, hg, hconj⟩
    rw [hp] at hconj
    obtain ⟨z, hz⟩ := isConj_iff.mp hconj
    refine ⟨x i ^ n, rfl, P g, ⟨g, hg, rfl⟩, ?_⟩
    rw [← hz]
    simpa only [inv_inv] using charpoly_conj z⁻¹ (AdelicGL.rational K r (L (x i ^ n)))

/-- A vanishing identity on compactly supported continuous anti-genuine functions
with a nonzero measure on each centralizer quotient and locally finite orbital measures. -/
def PowerOrbitVanishing (x : ι → B.Levi K) (d : ι → ℂ) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace E := borel E
  ∃ ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((T) (x i)))),
    (∀ i, ν i ≠ 0) ∧
    (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
      (twistedOrbitFunction (MonoidHom.id E) ((T) (x i)) id))) ∧
    ∀ f : C_c(E, ℂ), kpTraceAntiGenuine κ C.ε f →
      ∑' i, d i * orbitalIntegral ((T) (x i)) (ν i) f = 0

theorem PowerOrbitVanishing.eq_zero (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (hB : B.length = 1)
    {x : ι → B.Levi K} (hx : Function.Injective fun i => KPLeviClass.mk B (x i ^ n))
    {d : ι → ℂ} (h : C.PowerOrbitVanishing B x d) (i : ι) : d i = 0 := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ht, hl, hs, -⟩ := C.tensorTopology (by omega)
  obtain ⟨ν, hn, hf, hz⟩ := h
  exact (C.powerOrbitFamily B hr h1 hB x hx).eq_zero C.ε hn hf hz i

end KPTraceCoverData
end Langlands.KazhdanPatterson
