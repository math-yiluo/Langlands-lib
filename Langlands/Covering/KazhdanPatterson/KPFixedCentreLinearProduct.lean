import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestDescent
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestProduct

/-! # Products of tests on the determinant norm one group -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
open Filter Topology MeasureTheory
open scoped Classical RestrictedProduct
namespace Langlands.KazhdanPatterson

open Global TraceFormula AdelicBlockDeterminantCharacter
open private normOneCoordinates scalarSection from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open private normalize_central from Langlands.Covering.KazhdanPatterson.KPFixedCentreAdelicOrbit

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun v : V => GeneralLinear r (KTheory.placeCompletion K v)
local notation "G" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "Ψ" => kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r
local notation "U" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces 1) r
local notation "E" => kpAdelicGLEval r
local notation "X" => Πʳ v : V, [L v, U v]

variable (hr : r ≠ 0)
local notation "N" => kpOrbitNormalize (K := K) hr

/-- Assemble the coordinates and remove the split scalar. -/
def kpTraceLinearQuotient :
    X →* G := (N).toMonoidHom.comp (Ψ).toMulEquiv.toMonoidHom

local notation "p" => kpTraceLinearQuotient (K := K) hr

private theorem normalize_id (g : G) : N g.val = g := by
  have hg : determinantNorm K r g.val = 1 := g.property
  apply Subtype.ext
  change (scalarSection (determinantNorm K r g.val))⁻¹ * g.val = g.val
  rw [hg, map_one, inv_one, one_mul]

private theorem linear_open : IsOpenQuotientMap p := by
  let e := normOneCoordinates (K := K) hr
  exact ⟨Prod.snd_surjective.comp (e.surjective.comp (Ψ).surjective),
    (N).continuous.comp (Ψ).continuous, isOpenMap_snd.comp (e.isOpenMap.comp (Ψ).isOpenMap)⟩

private theorem linear_central (x : X) (hx : p x ∈ Subgroup.center G) (v : V) :
    x v ∈ Subgroup.center (L v) := by
  obtain ⟨a, _, ha⟩ := kpTrace_normOne_center_scalar hr _ hx
  rw [Subgroup.mem_center_iff]
  intro y
  let g := Ψ (RestrictedProduct.mulSingle U v y)
  have he : E v g = y := by
    rw [show g = Ψ (RestrictedProduct.mulSingle U v y) from rfl, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
    exact Pi.mulSingle_eq_same (M := L) v y
  have hc : Commute (E v (p x).val) y := by
    rw [← ha, ← he]
    exact (AdelicGL.scalar_commute K r a g).map (E v)
  have hd : Commute (E v (p x).val * (E v (Ψ x))⁻¹) y := normalize_central hr (Ψ x) v y
  have ht := hd.inv_left.mul_left hc
  rw [mul_inv_rev, inv_mul_cancel_right, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph] at ht
  exact ht.symm.eq

private theorem single_central (v : V) (z : Subgroup.center (L v)) :
    p (RestrictedProduct.mulSingle U v z.val) ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨x, rfl⟩ := (linear_open (K := K) hr).surjective g
  rw [← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro i
  change x i * Pi.mulSingle (M := L) v z.val i = Pi.mulSingle (M := L) v z.val i * x i
  by_cases hi : i = v
  · subst i; simpa using Subgroup.mem_center_iff.mp z.property (x v)
  · simp [Pi.mulSingle_eq_of_ne hi]

/-- The local restriction of a character on the norm one centre includes
normalization by the positive scalar after insertion at the given place. -/
def kpTraceLinearRestriction (Ω : Subgroup.center G →* ℂˣ) (v : V) :
    Subgroup.center (L v) →* ℂˣ :=
  Ω.comp ((((p).comp (RestrictedProduct.mulSingleMonoidHom U v)).comp
    (Subgroup.center (L v)).subtype).codRestrict _ (single_central hr v))

/-- A compact representative with a prescribed linear product for the full average. -/
theorem exists_kpTraceLinearProduct (Ω : Subgroup.center G →* ℂˣ) (hΩ : Continuous Ω)
    (ht : ∀ z : Subgroup.center G, z.val ∈ Δ → Ω z = 1) {f : ∀ v : V, L v → ℂ}
    (hf : IsKPRestrictedTest U (kpTraceLinearRestriction hr Ω) f)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure (Subgroup.center G)) [μ.IsHaarMeasure] :
    ∃ t : KPTraceCentralTest Δ, t.μ = μ ∧ t.ω = Ω ∧ KPTraceCoverData.IsLinearProduct t.full f ∧
      Function.support t.f ⊆ Function.support t.full := by
  let := kpTraceNormOneRational_discrete K r
  let e := (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).toHomeomorph
  let : T2Space G := e.symm.isEmbedding.t2Space
  have hN : IsOpenQuotientMap N := by
    let b := normOneCoordinates (K := K) hr
    exact ⟨Prod.snd_surjective.comp b.surjective, (N).continuous, isOpenMap_snd.comp b.isOpenMap⟩
  let : SecondCountableTopology (NumberField.AdeleRing (NumberField.RingOfIntegers K) K) :=
    adeles_secondCountableTopology K
  let : SecondCountableTopology (Matrix (Fin r) (Fin r) (Adeles K)) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → Adeles K))
  have : SecondCountableTopology (Matrix (Fin r) (Fin r) (Adeles K))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (AdelicGL K r) := Units.isEmbedding_embedProduct.secondCountableTopology
  let := hN.locallyCompactSpace
  let := IsOpenQuotientMap.secondCountableTopology hN
  have hp : IsKPTestQuotient p Ω (kpTraceLinearRestriction hr Ω) := by
    refine ⟨(linear_open hr).isQuotientMap, linear_central hr, hΩ, ?_⟩
    intro i z hz
    apply congrArg Ω
    apply Subtype.ext
    change p _ = p (RestrictedProduct.mulSingle U i z.val)
    apply congrArg p
    congr 1
    exact Subsingleton.elim _ _
  obtain ⟨F, hF, he⟩ := hp.descend hf
  obtain ⟨B, hB, hC⟩ := kpTraceNormOneEmbedding_compact (K := K) hr
  obtain ⟨t, hfull, hm, hw, _, hs⟩ := hF.realize μ (1 : Unit →* Subgroup.center G) Δ hΩ ht hB hC
  refine ⟨t, hm, hw, ?_, by rwa [hfull]⟩
  rw [hfull]
  have hl := eventually_cofinite.mp (eventually_adelicTameLinearLevel_eq (K := K) 1 r)
  filter_upwards [hf.product, eventually_ge_atTop hl.toFinset] with S hS hT g hg
  let x := (Ψ).symm g.val
  have hx (v : V) : x v = E v g.val := kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 r v g.val
  have hp' : p x = g := by
    change N (Ψ ((Ψ).symm g.val)) = g
    rw [(Ψ).apply_symm_apply, normalize_id]
  have hv (v : V) (h : v ∉ S) : x v ∈ U v := by
    have hlv : U v = GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings v) :=
      of_not_not fun hn => h (hT (hl.mem_toFinset.mpr hn))
    rw [hlv, hx]
    exact hg v h
  exact (congrArg F hp'.symm).trans ((he x).trans ((hS x hv).trans
    (Finset.prod_congr rfl fun v _ => congrArg (f v) (hx v))))

end Langlands.KazhdanPatterson
