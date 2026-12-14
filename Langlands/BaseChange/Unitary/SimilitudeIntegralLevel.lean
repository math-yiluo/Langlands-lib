import Langlands.BaseChange.Unitary.SimilitudeChartFibreSums
import Langlands.BaseChange.Unitary.SimilitudeIntegralDatum
import Langlands.BaseChange.Unitary.SimilitudeIntegralVariables
import Langlands.BaseChange.Unitary.SimilitudeChartTorus

/-! # Integral coordinates and the hyperspecial level in an integral chart -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.FiniteUnitary
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped WithZero CategoryTheory.MonObj NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.BaseChange.Unitary

open private base_algebra_entry base_algebra_multiplier from
  Langlands.BaseChange.Unitary.SimilitudeRealizedComparisonNaturality

namespace IntegralBasis

variable {k B S T κ : Type} [Field k] [NumberField k] [Ring B] [Algebra k B]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
    [CommRing T] [Algebra k T] {n : ℕ} [NeZero n]

/-- On a completion the compact powers criterion gives the actual adic integers. -/
theorem compactPowers_completion (v : Langlands.Global.FinitePlace k) (x : FiniteCompletion k v) :
    HasCompactPowers x ↔ x ∈ v.adicCompletionIntegers k := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  refine (Iff.trans (HasCompactPowers.iff_mem_integers (LocalFieldData.ofInstances (FiniteCompletion k v)) x) ?_)
  change ValuativeRel.valuation (FiniteCompletion k v) x ≤ 1 ↔ Valued.v x ≤ (1 : ℤᵐ⁰)
  simpa only [map_one] using ((Valuation.vle_iff_le (ValuativeRel.valuation (FiniteCompletion k v))).symm.trans
    (FiniteCompletion.valuativeRel_vle v x 1))

omit [NumberField k] in
/-- A lattice test for the matrix and compactness for the multiplier determine all four
families of integral similitude coordinates. -/
theorem values_iff_level (b : Module.Basis κ k B) (σ : AlgebraInvolution k B)
    (C : SimilitudeModel.{0,0} S n) (O : Subring T)
    (e : C.G →* (σ.baseChange T).similitudes)
    (hmat : ∀ g, ((e g).val.1 : T ⊗[k] B) ∈ lattice b O ↔
      ∀ i j : Fin n, HasCompactPowers (C.linearMatrix g i j))
    (hmul : ∀ g, HasCompactPowers (C.multiplier g).val → (e g).val.2.val ∈ O) (g : C.G) :
    (∀ i, σ.similitudeValues b (e g) i ∈ O) ↔ g ∈ C.K.subgroup := by
  have hm (x : C.G) (hx : x ∈ C.K.subgroup) : (e x).val.2.val ∈ O := by
    have hp : HasCompactPowers x := ⟨C.K.subgroup, C.K.isCompact, fun j => pow_mem hx j⟩
    exact hmul x (hp.map ((Units.coeHom S).comp C.multiplier)
      (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)))
  have he (x : C.G) : ((e x).val.1 : T ⊗[k] B) ∈ lattice b O ↔
      (C.matrixUnit x).val ∈ C.unitary.order := by
    rw [hmat, C.mem_order_iff_hasCompactPowers]
    rfl
  rw [similitudeValues_mem_iff]
  have hi := he g⁻¹
  rw [map_inv, map_inv] at hi
  exact ⟨fun h => ⟨(he g).mp h.1, hi.mp h.2.1⟩, fun h =>
    ⟨(he g).mpr h.1, hi.mpr h.2, hm g h, by
      have hh := hm g⁻¹ (inv_mem h)
      rw [map_inv] at hh
      exact hh⟩⟩

end IntegralBasis

namespace SimilitudeIntegralDatum

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ} [NeZero n]
  {D : SimilitudeStableBaseChangeGlobalDatum k M L B n l} {v : Langlands.Global.FinitePlace k}
  (A : SimilitudeIntegralDatum D v)

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
local instance completionCharZero : CharZero (FiniteCompletion k v) := Algebra.charZero_of_charZero k _
local instance integralPrime : Fact A.prime.Prime := A.isPrime

/-- Use the integral chart for the comparison of the two groups. -/
def comparison : SimilitudeChartComparison A.prescribed A.model :=
  SimilitudeRealizationCharts.atChart A.prescribed A.model A.charts A.q A.adj

local notation "σ" => D.involution.involution
local notation "R" => A.comparison.localEquiv
local notation "F" => FiniteCompletion k v
local notation "O" => (adicCompletionIntegers k v).toSubring
local notation "χ" => affinePointsEquiv D.basis (σ) (CommAlgCat.of k (F))

/-- The basis lattice on the algebra is the matrix order in the lower model. -/
theorem base_matrix (x : A.model.base.G) :
    HasIntegralCoordinates D.basis v ((χ ((R).base x)).val.1 : F ⊗[k] B) ↔
      ∀ i j : Fin n, HasCompactPowers (A.model.base.linearMatrix x i j) := by
  rw [A.integral]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have he : A.q ((χ ((R).base x)).val.1 : F ⊗[k] B) i j =
      (IntegralBasis.centerEquiv A.place M).symm (A.model.base.linearMatrix x i j) :=
    base_algebra_entry A.prescribed A.q A.model A.charts.α A.charts.β A.charts.continuous
      A.charts.continuous_symm A.charts.scalar A.charts.conjugation A.adj x i j
  rw [he]
  let b := IntegralBasis.centerEquiv A.place M
  change (∀ w : FinitePlacesAbove M v, b (b.symm _) w ∈ w.1.adicCompletionIntegers M) ↔ _
  rw [AlgEquiv.apply_symm_apply, HasCompactPowers.pi_iff]
  exact forall_congr' fun w => (IntegralBasis.compactPowers_completion w.1 _).symm

/-- The ordinary integral variables cut out precisely the lower hyperspecial group. -/
theorem base_level (x : A.model.base.G) :
    (R).base x ∈ similitudeIntegralVariables D.basis (σ) v ↔ x ∈ A.model.base.K.subgroup := by
  refine IntegralBasis.values_iff_level D.basis (σ) A.model.base (O)
    ((χ).toMonoidHom.comp (R).base.toMonoidHom) A.base_matrix ?_ x
  intro g hg
  have he : (χ ((R).base g)).val.2 = A.model.base.multiplier g :=
    base_algebra_multiplier A.prescribed A.q A.model A.charts.α A.charts.β A.charts.continuous
      A.charts.continuous_symm A.charts.scalar A.charts.conjugation A.adj g
  change (χ ((R).base g)).val.2.val ∈ v.adicCompletionIntegers k
  rw [he]
  exact (IntegralBasis.compactPowers_completion v _).mp hg

end SimilitudeIntegralDatum
end Langlands.BaseChange.Unitary
