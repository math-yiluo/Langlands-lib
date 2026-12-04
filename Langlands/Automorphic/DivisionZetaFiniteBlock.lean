import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement
import Langlands.Automorphic.DivisionZetaNormLocalization
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.GodementJacquet.SimpleAlgebra.SimpleZetaUnitHaar
import Langlands.TraceFormula.AdelicFiniteBlockHaar

/-! # Finite-block integration of adelic zeta integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.GodementJacquet.SimpleAlgebra
open Langlands.Automorphic.DivisionHeckeClass

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "L" p:max => FiniteCompletion F p ⊗[F] A
local notation "Gp" p:max => PlaceGroupPoints F G (Sum.inr p)
local notation "Ad" => AdelicGroupPoints F G

private local instance algebraTop (p : FinitePlace F) : TopologicalSpace (L p) :=
  moduleTopology (FiniteCompletion F p) (L p)

private local instance algebraModuleTop (p : FinitePlace F) : IsModuleTopology (FiniteCompletion F p) (L p) :=
  ⟨rfl⟩

private local instance algebraMeasurable (p : FinitePlace F) : MeasurableSpace (L p) :=
  placeBorel p

private local instance algebraBorelSpace (p : FinitePlace F) : BorelSpace (L p) :=
  ⟨rfl⟩

private local instance unitsMeasurable (p : FinitePlace F) : MeasurableSpace (L p)ˣ :=
  borel _

private local instance unitsBorel (p : FinitePlace F) : BorelSpace (L p)ˣ :=
  ⟨rfl⟩

/-- The place chart with its existing topology. -/
abbrev finiteUnitChart (p : FinitePlace F) : Gp p ≃ₜ* (L p)ˣ :=
  FiniteAlgebraUnits.PlaceChart.placeChart A p (AlgEquiv.refl : L p ≃ₐ[FiniteCompletion F p] L p)

/-- Each additive Haar measure in a local zeta integral determines a multiplicative Haar
measure on the corresponding group of local points. Both the integral and its absolute
convergence are preserved. -/
theorem exists_placeZetaHaar (p : FinitePlace F) (addMeasure : Measure (L p)) [addMeasure.IsAddHaarMeasure] :
    ∃ ν : Measure (Gp p), ν.IsHaarMeasure ∧
      ∀ φ f : L p → ℂ, (∀ x, ¬IsUnit x → f x = 0) → ∀ u : ℂ,
        let a := fun g : Gp p => φ ((finiteUnitChart F A p g : (L p)ˣ) : L p) *
          f ((finiteUnitChart F A p g : (L p)ˣ) : L p) *
          (finiteReducedNormAbs F A p g : ℂ) ^ u
        let absF := (CompletionPadic.topologicalData p).normalizedAbs
        let n := reducedDegree F A
        (Integrable (simpleZetaIntegrand absF n φ f u) addMeasure ↔ Integrable a ν) ∧
        simpleZetaIntegral absF n addMeasure φ f u = ∫ g, a g ∂ν := by
  let K := FiniteCompletion F p
  let D := CompletionPadic.topologicalData p
  let : ValuativeRel K := D.valuativeRel
  let : IsNonarchimedeanLocalField K := D.localField
  let : IsTopologicalRing (L p) := IsModuleTopology.isTopologicalRing K (L p)
  let : Algebra.IsCentral K (L p) := isCentral_baseChange F A K
  let : IsSimpleRing (L p) := isSimpleRing_baseChange F A K
  obtain ⟨newHaar, hη, hz⟩ := exists_simpleZetaUnitHaar (F := K) addMeasure
  let : newHaar.IsHaarMeasure := hη
  let e := finiteUnitChart F A p
  let ν := Measure.map e.symm newHaar
  let em := e.symm.toHomeomorph.toMeasurableEquiv
  have hm : MeasurePreserving em newHaar ν := ⟨em.measurable, rfl⟩
  have hnorm (g : Gp p) :
      Langlands.GodementJacquet.SimpleAlgebra.reducedNormAbs (F := K) (e g) =
        finiteReducedNormAbs F A p g := by
    rw [reducedNormAbs_apply, D.residueNormalizedAbsoluteValue_eq_normalizedAbs,
      finiteReducedNormAbs_eq_normalizedAbs]
    rfl
  have habs : (Langlands.LocalField.residueNormalizedAbsoluteValue K : K → ℝ) = D.normalizedAbs :=
    funext D.residueNormalizedAbsoluteValue_eq_normalizedAbs
  refine ⟨ν, e.symm.isHaarMeasure_map newHaar, ?_⟩
  intro φ f hf u a absF n
  obtain ⟨hi, hv⟩ := hz φ f hf u
  rw [habs, reducedDegree_baseChange F A K] at hi hv
  have ha : a ∘ em = unitZetaIntegrand (F := K) φ f u := by
    funext g
    change φ (e (e.symm g)).val * f (e (e.symm g)).val *
      (finiteReducedNormAbs F A p (e.symm g) : ℂ) ^ u = _
    rw [← hnorm, e.apply_symm_apply]
    rfl
  rw [← ha] at hi hv
  rw [hm.integrable_comp_emb em.measurableEmbedding] at hi
  simp only [Function.comp_apply] at hv
  rw [hm.integral_comp em.measurableEmbedding a] at hv
  exact ⟨hi, hv⟩

variable (S : Finset (FinitePlace F))

local notation "sel" => finitePlaceSelection F S
local notation "C" => finiteFactorComplement F G sel

private theorem integrable_exterior_of_integrable_product {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {addMeasure : Measure X} {ν : Measure Y} [SFinite addMeasure] [SFinite ν]
    (a : X → ℂ) (b : Y → ℂ)
    (ha : (∫ x, a x ∂addMeasure) ≠ 0) (h : Integrable (fun q : X × Y => a q.1 * b q.2) (addMeasure.prod ν)) :
    Integrable b ν := by
  by_contra hb
  apply ha
  calc
    (∫ x, a x ∂addMeasure) = ∫ _ : X, (0 : ℂ) ∂addMeasure := by
      apply integral_congr_ae
      filter_upwards [h.prod_right_ae] with x hx
      by_contra hax
      exact hb ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hax) b).mp hx)
    _ = 0 := by simp

/-- Choose the complementary Haar measure once, from the additive measures on the
finite block. Every test and coefficient that factor over this block give an exact
factorization with the actual local additive zeta integrals. Absolute convergence
passes to the complement whenever the finite product is nonzero. -/
def DivisionZetaFiniteBlockStatement (addMeasure : ∀ p : S, Measure (L p.val))
    [∀ p, (addMeasure p).IsAddHaarMeasure] : Prop :=
    ∃ newHaar : Measure C, newHaar.IsHaarMeasure ∧
      ∀ (Φ : AdelicAlgebra F A → ℂ) (f : Ad → ℂ)
        (φ c : ∀ p : S, L p.val → ℂ) (Φrest frest : C → ℂ),
        (∀ p : S, ∀ x, ¬IsUnit x → c p x = 0) →
        (∀ (z : ∀ p : S, Gp p.val) (k : C),
          Φ (adelicUnitEquiv F A (insertFiniteFactors F G sel z * k.val) : AdelicAlgebra F A) =
          (∏ p, φ p (finiteUnitChart F A p.val (z p)).val) * Φrest k) →
        (∀ (z : ∀ p : S, Gp p.val) (k : C), f (insertFiniteFactors F G sel z * k.val) =
          (∏ p, c p (finiteUnitChart F A p.val (z p)).val) * frest k) →
        ∀ u : ℂ,
          let a := ∏ p : S, simpleZetaIntegral (CompletionPadic.topologicalData p.val).normalizedAbs
            (reducedDegree F A) (addMeasure p) (φ p) (c p) u
          let b := fun k : C => Φrest k * frest k * (reducedNormAbs F A k.val : ℂ) ^ u
          zetaIntegral F A Φ f u = a * (∫ k, b k ∂newHaar) ∧
          (a ≠ 0 → Integrable (zetaIntegrand F A Φ f u) Measure.haar → Integrable b newHaar)

set_option maxHeartbeats 2800000 in
/-- Transport the local multiplicative measures to the finite block and apply the product
integration formula to the localized reduced-norm powers. -/
theorem divisionZetaFiniteBlock (addMeasure : ∀ p : S, Measure (L p.val))
    [∀ p, (addMeasure p).IsAddHaarMeasure] : DivisionZetaFiniteBlockStatement F A S addMeasure := by
  classical
  let : SecondCountableTopology C := inferInstanceAs (SecondCountableTopology (C : Set Ad))
  have hLocal (p : S) := exists_placeZetaHaar F A p.val (addMeasure p)
  choose ν hν hLocal using hLocal
  let : ∀ p : S, (ν p).IsHaarMeasure := hν
  obtain ⟨newHaar, hη, hsplit, hint⟩ := adelicFiniteBlockHaar F G S ν Measure.haar
  let : newHaar.IsHaarMeasure := hη
  refine ⟨newHaar, hη, ?_⟩
  intro Φ f φ c Φrest frest hc hΦ hf u a b
  let d (p : S) (x : Gp p.val) :=
    φ p (finiteUnitChart F A p.val x).val * c p (finiteUnitChart F A p.val x).val *
      (finiteReducedNormAbs F A p.val x : ℂ) ^ u
  have hfactor (z : ∀ p : S, Gp p.val) (k : C) :
      zetaIntegrand F A Φ f u (insertFiniteFactors F G sel z * k.val) =
        (∏ p, d p (z p)) * b k := by
    let z' (p : FinitePlace F) : Gp p := if hp : p ∈ S then z ⟨p, hp⟩ else 1
    have hz : (fun p : S => z' p.val) = z := funext fun p => dite_eq_left p.property
    have hn (k : C) :
        (reducedNormAbs F A (insertFiniteFactors F G sel z * k.val) : ℂ) ^ u =
          (∏ p : S, (finiteReducedNormAbs F A p.val (z p) : ℂ) ^ u) *
            (reducedNormAbs F A k.val : ℂ) ^ u := by
      have hins : insertFiniteFactors F G sel z =
          (S.toList.map fun p => ofPlace F G (.inr p) (z' p)).prod :=
        (congrArg (fun q : ∀ p : S, Gp p.val => insertFiniteFactors F G sel q) hz).symm.trans
          (insertFiniteFactors_eq_list_prod F G S z')
      have hprod :
          (∏ p ∈ S, (finiteReducedNormAbs F A p (z' p) : ℂ) ^ u) =
            ∏ p : S, (finiteReducedNormAbs F A p.val (z p) : ℂ) ^ u := by
        rw [← Finset.prod_coe_sort]
        exact Finset.prod_congr rfl fun p _ =>
          congrArg (fun x : Gp p.val => (finiteReducedNormAbs F A p.val x : ℂ) ^ u) (congrFun hz p)
      rw [hins, divisionZetaNormLocalization F A S z' k.val u, hprod]
    rw [zetaIntegrand, hΦ, hf, hn]
    simp only [d, b, Finset.prod_mul_distrib]
    ring
  have hlocal (p : S) :
      (∫ x, d p x ∂(ν p)) =
        simpleZetaIntegral (CompletionPadic.topologicalData p.val).normalizedAbs
          (reducedDegree F A) (addMeasure p) (φ p) (c p) u :=
    (hLocal p (φ p) (c p) (hc p) u).2.symm
  have ha : (∫ z, (∏ p, d p (z p)) ∂Measure.pi ν) = a := by
    rw [integral_fintype_prod_eq_prod d]
    simp only [hlocal, a]
  constructor
  · unfold zetaIntegral
    rw [hint _ b d hfactor]
    simp only [hlocal, a]
  · intro hn h
    let l (z : ∀ p : S, Gp p.val) := ∏ p, d p (z p)
    have hp : Integrable (fun q : (∀ p : S, Gp p.val) × C => l q.1 * b q.2)
        ((Measure.pi ν).prod newHaar) :=
      (hsplit.integrable_comp_of_integrable h).congr
        (Filter.Eventually.of_forall fun q => hfactor q.1 q.2)
    have hne : (∫ z, (∏ p, d p (z p)) ∂Measure.pi ν) ≠ 0 := ha.symm ▸ hn
    exact integrable_exterior_of_integrable_product (addMeasure := Measure.pi ν)
      («ν» := newHaar) l b hne hp

end Langlands.Automorphic.DivisionZeta
