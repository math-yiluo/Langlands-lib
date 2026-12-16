import Langlands.Covering.KazhdanPatterson.KPFixedCentreLinearProduct
import Langlands.Covering.KazhdanPatterson.KPFixedCentreInsertion
import Langlands.Covering.KazhdanPatterson.KPTraceInsertionWord

/-! # Ordered translations of compact representatives of full products -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter Function
open scoped Classical RestrictedProduct CompactlySupported

section Word
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} (t : KPTraceCentralTest Γ)
  {W : Type*} {X : W → Type*} [∀ w, TopologicalSpace (X w)] [∀ w, T2Space (X w)]
  [∀ w, SecondCountableTopology (X w)] [∀ w, MeasurableSpace (X w)] [∀ w, BorelSpace (X w)]
  (ν : ∀ w, Measure (X w)) [∀ w, IsFiniteMeasureOnCompacts (ν w)] [∀ w, SFinite (ν w)]
  (j : ∀ w, C(X w, H)) (b : ∀ w, C_c(X w, ℂ))

/-- Apply compact families of left translates to a central test, starting
with the rightmost letter and keeping the central data. -/
def KPTraceCentralTest.translateWord (l : List W) : KPTraceCentralTest Γ :=
  l.foldr (fun w s => s.translate (ν w) (j w) (b w)) t

namespace KPTraceCentralTest

omit [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H]
  [∀ w, T2Space (X w)] [∀ w, SecondCountableTopology (X w)] [∀ w, SFinite (ν w)] in
theorem translateWord_centre (l : List W) :
    t.ω = (t.translateWord ν j b l).ω ∧ t.μ = (t.translateWord ν j b l).μ := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => exact ih

theorem translateWord_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (dg : Measure H) [dg.IsHaarMeasure] (R : H →* (E →L[ℂ] E))
    (hc : ∀ y, Continuous fun g => R g y) (A : W → (E →L[ℂ] E))
    (ha : ∀ w x, A w x = ∫ g, b w g • R (j w g) x ∂ν w) (l : List W) (x : E) :
    (∫ g, (t.translateWord ν j b l).cut g • R g x ∂dg) =
      (l.map A).prod (∫ g, t.cut g • R g x ∂dg) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons, List.prod_cons]
    refine ((t.translateWord ν j b l).translate_action (ν w) (j w) (b w) dg R hc x).trans ?_
    rw [← ha, ih]
    rfl
end KPTraceCentralTest

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {p : (Πʳ i, [G i, K i]) →* H} {f : ∀ i, G i → ℂ}
  (i : W → ι) (a : ∀ w, X w → G (i w))
  (hj : ∀ w x, j w x = p (RestrictedProduct.mulSingle K (i w) (a w x)))

include hj in
/-- Translation on the global group corresponds to insertion in one local
factor, even when the letter is expressed in different local coordinates. -/
theorem HasKPTestProduct.translateAt (h : HasKPTestProduct p t.full f) (w : W) :
    HasKPTestProduct p (t.translate (ν w) (j w) (b w)).full
      (kpTraceInsertAt (ν w) (i w) (a w) (b w) f) := by
  filter_upwards [h, eventually_ge_atTop ({i w} : Finset ι)] with S hS hSi g hg
  have hi : i w ∈ S := hSi (Finset.mem_singleton_self _)
  rw [KPTraceCentralTest.translate_full, ← Finset.mul_prod_erase _ _ hi,
    kpTraceInsertAt, update_self, kpTraceInsert, ← integral_mul_const]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  let u := RestrictedProduct.mulSingle K (i w) (a w x)
  have hu (k : ι) (hk : k ≠ i w) : (u⁻¹ * g) k = g k := by
    change (Pi.mulSingle (i w) (a w x) k)⁻¹ * g k = g k
    simp [Pi.mulSingle_eq_of_ne hk]
  have he : (j w x)⁻¹ * p g = p (u⁻¹ * g) := by rw [hj, map_mul, map_inv]
  rw [he, hS _ (fun k hk => by rw [hu k (fun e => hk (e.symm ▸ hi))]; exact hg k hk),
    ← Finset.mul_prod_erase _ _ hi, mul_assoc]
  have hui : (u⁻¹ * g) (i w) = (a w x)⁻¹ * g (i w) := by
    change (Pi.mulSingle (i w) (a w x) (i w))⁻¹ * g (i w) = _
    rw [Pi.mulSingle_eq_same]
  rw [hui]
  congr 2
  exact Finset.prod_congr rfl fun k hk => by
    have hki := (Finset.mem_erase.mp hk).1
    rw [hu k hki, update_of_ne hki]

include hj in
theorem HasKPTestProduct.translateWord (h : HasKPTestProduct p t.full f) (l : List W) :
    HasKPTestProduct p (t.translateWord ν j b l).full
      (kpTraceInsertWordAt ν i a (fun w => b w) l f) := by
  induction l with
  | nil => exact h
  | cons w l ih => exact HasKPTestProduct.translateAt _ ν j b i a hj ih w

end Word

section Linear
open Global TraceFormula AdelicBlockDeterminantCharacter KPTraceCoverData
open private normalize_id linear_open linear_central from
  Langlands.Covering.KazhdanPatterson.KPFixedCentreLinearProduct
open private eventually_integral outside_finset from
  Langlands.Covering.KazhdanPatterson.KPFixedCentreTestProduct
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

local notation "p" => kpTraceLinearQuotient (K := K) hr

/-- Restrict the quotient formula to the determinant norm one group. -/
theorem HasKPTestProduct.linear {F : G → ℂ} {f : ∀ v : V, L v → ℂ}
    (h : HasKPTestProduct p F f) : IsLinearProduct F f := by
  have hl := eventually_cofinite.mp (eventually_adelicTameLinearLevel_eq (K := K) 1 r)
  filter_upwards [h, eventually_ge_atTop hl.toFinset] with S hS hT g hg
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
  exact (congrArg F hp'.symm).trans ((hS x hv).trans
    (Finset.prod_congr rfl fun v _ => congrArg (f v) (hx v)))

/-- The full restricted test with the specified central character descends
through split normalization. Thus its norm one product determines all values. -/
theorem KPTraceCoverData.IsLinearProduct.quotient {Ω : Subgroup.center G →* ℂˣ}
    (hΩ : Continuous Ω) {F : G → ℂ} {f : ∀ v : V, L v → ℂ}
    (hf : IsKPRestrictedTest U (kpTraceLinearRestriction hr Ω) f)
    (h : IsLinearProduct F f) : HasKPTestProduct p F f := by
  have hp : IsKPTestQuotient p Ω (kpTraceLinearRestriction hr Ω) := by
    refine ⟨(linear_open hr).isQuotientMap, linear_central hr, hΩ, ?_⟩
    intro i z hz
    apply congrArg Ω
    apply Subtype.ext
    change p _ = p (RestrictedProduct.mulSingle U i z.val)
    apply congrArg p
    congr 1
    exact Subsingleton.elim _ _
  obtain ⟨s, _, he⟩ := hp.descend hf
  have hs := HasKPTestProduct.of_restricted («p» := p) (F := s) hf he
  have eq : F = s := by
    funext g
    obtain ⟨S,hS,hS',hg⟩ := (h.and ((hs.linear hr).and (outside_finset (eventually_integral g)))).exists
    exact (hS g hg).trans (hS' g hg).symm
  rwa [eq]

end Linear
end Langlands.KazhdanPatterson
