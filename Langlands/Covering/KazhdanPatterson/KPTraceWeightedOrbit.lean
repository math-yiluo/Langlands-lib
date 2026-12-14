import Langlands.Covering.KazhdanPatterson.KPTraceAdelicOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceWeylProduct
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedIntegral

/-! # Local Weyl factors in adelic orbital comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global
open scoped Classical
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (S : Finset (FinitePlace K))
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "C" => twistedCentralizer (MonoidHom.id _)
local notation "T" => kpSelectedCoverPlaces S
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r

/-- The selected finite places and all infinite places in a single enumeration. -/
def kpTracePlaces : Fin (T).card ↪ V where
  toFun i := ((T).equivFin.symm i).val
  inj' _ _ h := (T).equivFin.symm.injective (Subtype.ext h)

local notation "e" => kpTracePlaces S

theorem kpTracePlaces_mem (i : Fin (T).card) : e i ∈ T := ((T).equivFin.symm i).property

theorem kpTracePlaces_prod {M : Type} [CommMonoid M] (a : V → M) :
    (∏ i, a (e i)) = ∏ w ∈ T, a w := by
  rw [← Finset.prod_attach T a, ← Finset.univ_eq_attach]
  exact Fintype.prod_equiv (T).equivFin.symm _ _ fun _ => rfl

/-- Weyl multiplier at any place, with complex multiplicity at infinity. -/
def kpTracePlaceWeyl (x : RationalGL K r) : V → ℝ :=
  Sum.elim (kpTraceFiniteWeyl x) (kpTraceInfiniteWeyl x)

theorem kpTracePlaces_weyl {x : RationalGL K r} (hx : IsRegularSemisimple x)
    (hs : kpTraceWeylSupport x hx ⊆ S) : (∏ i, (kpTracePlaceWeyl x (e i) : ℂ)) = 1 := by
  rw [← Complex.ofReal_prod, kpTracePlaces_prod, kpSelectedCoverPlaces, Finset.prod_disjSum,
    mul_comm]
  exact (congrArg Complex.ofReal (kpTrace_weyl_product hx S hs)).trans Complex.ofReal_one

set_option maxHeartbeats 800000 in
/-- Pointwise matching with Weyl multipliers suffices if the complementary factor
only depends on the coordinates outside the selected places. -/
theorem kpTraceOrbitProducts.of_weyl {hr : r ≠ 0} {x y : RationalGL K r}
    (hx : IsRegularSemisimple x) (hy : IsRegularSemisimple y)
    (hs : kpTraceWeylSupport x hx ∪ kpTraceWeylSupport y hy ⊆ S)
    (f u : ∀ w : V, LeftQuotient (C ((B) w x)) → ℂ) (ψ : G → ℂ)
    (hψ : ∀ a b : G, (∀ w ∉ T, kpAdelicGLEval r w a = kpAdelicGLEval r w b) → ψ a = ψ b)
    {F U : LeftQuotient (C (R x)) → ℂ}
    (hF : ∀ a : G, F (Quotient.mk _ ((kpTraceNormSplit hr).symm a).2) =
      (∏ w ∈ T, f w (Quotient.mk _ (kpAdelicGLEval r w a))) * ψ (a⁻¹ * (R x).val * a))
    (hU : ∀ a : G, U (Quotient.mk _ ((kpTraceNormSplit hr).symm a).2) =
      (∏ w ∈ T, u w (Quotient.mk _ (kpAdelicGLEval r w a))) * ψ (a⁻¹ * (R x).val * a))
    (hm : ∀ w ∈ T, ∀ ν : Measure (LeftQuotient (C ((B) w x))), ν.Regular →
      (∀ g : (L) w, MeasurePreserving (rightTranslate _ g) ν ν) →
      (kpTracePlaceWeyl x w : ℂ) * (∫ q, f w q ∂ν) =
        (kpTracePlaceWeyl y w : ℂ) * ∫ q, u w q ∂ν) :
    kpTraceOrbitProducts e hr x F U := by
  have ht (a : G) : ψ (((kpTraceAdelicSplit e).symm a).2.val) = ψ a := by
    apply hψ
    intro w hw
    apply kpTraceAdelicSplit_snd
    rintro ⟨i,rfl⟩
    exact hw (kpTracePlaces_mem S i)
  refine ⟨fun i => f (e i), fun i => u (e i), fun a => ψ a.val, ?_, ?_, ?_⟩
  · intro a
    dsimp only
    rw [ht, hF, kpTracePlaces_prod S (fun w => f w (Quotient.mk _ (kpAdelicGLEval r w a)))]
  · intro a
    dsimp only
    rw [ht, hU, kpTracePlaces_prod S (fun w => u w (Quotient.mk _ (kpAdelicGLEval r w a)))]
  · intro ν hreg hright
    have hp := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ =>
      hm (e i) (kpTracePlaces_mem S i) (ν i) (hreg i) (hright i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      kpTracePlaces_weyl S hx (Finset.union_subset_iff.mp hs).1,
      kpTracePlaces_weyl S hy (Finset.union_subset_iff.mp hs).2, one_mul, one_mul] at hp
    exact hp

end Langlands.KazhdanPatterson
