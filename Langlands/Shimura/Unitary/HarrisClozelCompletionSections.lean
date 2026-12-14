import Langlands.Shimura.Unitary.HarrisClozelUnitarySectionWeights
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.CompletionResidueAdic

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open NumberField IsDedekindDomain.HeightOneSpectrum Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange Langlands.Correspondence
open Langlands.Unramified
open scoped CategoryTheory.MonObj Valued

namespace Langlands.Shimura.UnitaryFundamentalLemma
open KottwitzUnramified KottwitzLocal SatakeAlgebra LevelHecke CentralSimpleUnitaryData

variable {K : Type} [Field K] [NumberField K] {r p : ℕ} [Fact p.Prime]
local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove K P
local notation "I" => Fin (r + 1)
local notation "L" => LinearPoints K (r + 1) p
local notation "J" => linearLevel K (r + 1) p
local notation "F[" w "]" => CompletionPadic.padicField (K := K) (w : W).1

/-- The canonical valuation ring of the actual completed field is the adic integer ring. -/
theorem completion_integral_ring (w : W) :
    F[w].canonicalTopologicalData.Integers = (w.1.adicCompletionIntegers K).toSubring := by
  apply SetLike.ext
  intro x
  exact (F[w].canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers x).symm.trans
    (CompletionPadic.mem_adicCompletionIntegers_iff w.1 x).symm

theorem completion_residue_card (w : W) :
    F[w].canonicalTopologicalData.residueCardinality = p ^ inertiaDegree w := by
  rw [← KottwitzDual.residueCardinality_eq_pow_inertiaDegree w]
  let e : F[w].canonicalTopologicalData.Integers ≃+* w.1.adicCompletionIntegers K :=
    RingEquiv.subringCongr (completion_integral_ring w)
  exact (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv).trans
    (CompletionResidue.card_adicResidueField K w.1)

/-- The projection of the product linear group to the actual local general linear group. -/
def completionProjection (w : W) : L →* GeneralLinear (r + 1) F[w].Carrier :=
  (Pi.evalMonoidHom (fun v : W => GeneralLinear (r + 1) F[v].Carrier) w).comp
    (MulEquiv.piUnits (M := fun v : W => Matrix I I F[v].Carrier)).toMonoidHom

theorem mem_linearLevel_iff_completion (g : L) :
    g ∈ J ↔ ∀ w : W, completionProjection w g ∈ sphericalSubgroup F[w] r := by
  simp only [sphericalSubgroup, Conductor.mem_integralSubgroup]
  change ((∀ w : W, ∀ i j, (g.val w) i j ∈ w.1.adicCompletionIntegers K) ∧
      (∀ w : W, ∀ i j, (g.inv w) i j ∈ w.1.adicCompletionIntegers K)) ↔
    ∀ w : W, (∀ i j, (g.val w) i j ∈ F[w].canonicalTopologicalData.Integers) ∧
      (∀ i j, (g.inv w) i j ∈ F[w].canonicalTopologicalData.Integers)
  simp only [completion_integral_ring]
  exact ⟨fun h w => ⟨h.1 w, h.2 w⟩, fun h => ⟨fun w => (h w).1, fun w => (h w).2⟩⟩

abbrev CompletionCoset (w : W) (r : ℕ) := GeneralLinear (r + 1) F[w].Carrier ⧸ sphericalSubgroup F[w] r

variable (K r p) in
/-- Decompose linear level cosets as the product of the actual local coset spaces. -/
def completionCosets : L ⧸ J ≃ ∀ w : W, CompletionCoset w r where
  toFun := Quotient.lift (fun g : L => fun w => (completionProjection w g : CompletionCoset w r)) (by
    intro g h hgh
    funext w
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact (mem_linearLevel_iff_completion _).mp (QuotientGroup.leftRel_apply.mp hgh) w)
  invFun q := QuotientGroup.mk (s := J) ((MulEquiv.piUnits (M := fun w : W =>
    Matrix I I (w.1.adicCompletion K))).symm fun w => (q w).out)
  left_inv := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply QuotientGroup.eq.mpr
      apply (mem_linearLevel_iff_completion _).mpr
      intro w
      rw [map_mul, map_inv]
      apply QuotientGroup.eq.mp
      exact QuotientGroup.out_eq' (completionProjection w g : CompletionCoset w r)
  right_inv q := funext (fun w => QuotientGroup.out_eq' (q w))

variable [IsTotallyComplex K]

/-- The local spherical section at a projected coset is its weight at the corresponding
component of the linear Iwasawa valuation. -/
theorem completion_section_eq_weight (w : W) (z : I → ℂˣ) (q : L ⧸ J) :
    sphericalPrincipalSeriesSection F[w] z (completionCosets K r p q w).out =
      sphericalSectionWeight (p ^ inertiaDegree w) z (linearChartValuation.coset q w) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨b, hb, k, hk, rfl⟩ := linearChartValuation.exists_mul_eq g
    rw [IwasawaValuation.coset_mk, linearChartValuation.map_mul_mem _ _ hk,
      linearChartValuation_borel ⟨b, hb⟩]
    let t := completionProjection w b
    have hq : completionCosets K r p (↑(b * k) : L ⧸ J) w = (t : CompletionCoset w r) := by
      rw [QuotientGroup.mk_mul_of_mem _ hk]
      rfl
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (sphericalSubgroup F[w] r) t
    rw [hq, hl, sphericalPrincipalSeriesSection_rightInvariant F[w] z t
      (show sphericalOpenSubgroup F[w] r from l)]
    have hord (i : I) : F[w].canonicalTopologicalData.ord (t.val i i) =
        (linearBorelOrder ⟨b, hb⟩).toAdd w i := by
      rw [PadicField.TopologicalData.ord,
        discreteValuation_eq_of_vle F[w].canonicalTopologicalData Valued.v
          (CompletionPadic.topologicalData_vle w.1) (w.1.valuedAdicCompletion_surjective K)]
      rfl
    rw [sphericalPrincipalSeriesSection_of_isUpperTriangular F[w] r z t (hb w) _ hord,
      completion_residue_card]
    rfl

end Langlands.Shimura.UnitaryFundamentalLemma
