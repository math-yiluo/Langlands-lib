import Langlands.Representation.Archimedean.RealPrincipalSeriesTranspose
import Langlands.Representation.Archimedean.RealSmoothBanachDual
import Langlands.Representation.Archimedean.RealSmoothIntertwinerWordExtension
import Langlands.Global.RankinSelberg.RealStandardCompactDirac

/-! # Compact Haar evaluation of an extended principal-series transpose -/

noncomputable section

open Langlands.LocalFactor.Archimedean Langlands.KFiniteDual MeasureTheory
open Langlands.Global.RankinSelbergGlobal
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealPrincipalSeriesBanachPairing

open DerivativeSmoothVectors RealPrincipalSeriesHilbert RealStandardCompactBanach

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV uE

local notation "G" n:max => Langlands.GeneralLinear n ℝ
local notation "K" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "I" n:max => matrixModel ℝ n
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "KF" n:max ds:max => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation "D" n:max R:max => DerivativeSmoothVectors (I n) R
local notation:max "ε" n:max R:max => derivativeCLM (I n) R []
local notation "P" rank:max ds:max => RealStandardCompactBanach.representation (n := rank) ds

private def haarFunctional (n : ℕ) (φ : C(K n, ℂ)) : C(K n, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h => RealStandardCompactDirac.haarPairing h φ
      map_add' := by
        intro f g
        simp only [RealStandardCompactDirac.haarPairing, ContinuousMap.add_apply, add_mul]
        exact integral_add (OrthogonalFinitePolynomial.integrable_of_continuous _ (f.continuous.mul φ.continuous))
          (OrthogonalFinitePolynomial.integrable_of_continuous _ (g.continuous.mul φ.continuous))
      map_smul' := by
        intro c f
        simp only [RealStandardCompactDirac.haarPairing, ContinuousMap.smul_apply, smul_mul_assoc,
          integral_smul, RingHom.id_apply] }
    ‖φ‖ (fun f => by
      change ‖∫ k, f k * φ k ∂haarOrthogonal n‖ ≤ ‖φ‖ * ‖f‖
      have h := norm_integral_le_of_norm_le_const (μ := haarOrthogonal n)
        (f := fun k => f k * φ k) (C := ‖f‖ * ‖φ‖) (Filter.Eventually.of_forall fun k => by
          rw [norm_mul]
          exact mul_le_mul (f.norm_coe_le_norm k) (φ.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _))
      simpa only [probReal_univ, mul_one, mul_comm ‖f‖ ‖φ‖] using h)

/-- The extended transpose of a scalar compact-finite embedding has the compact Haar
evaluation identity on every genuine smooth vector of the inverse-character series. -/
def RealPrincipalSeriesBanachPairingStatement : Prop :=
  RealPrincipalSeriesWordBoundStatement.{uE} →
  ∀ (r : ℕ) (cs : List RealCharacterData), cs.length = r + 1 →
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (K (r + 1)) V)
      (π : (ℂ ⊗[ℝ] M (r + 1)) →ₗ⁅ℂ⁆ Module.End ℂ V)
      (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (R : G (r + 1) →* (E →L[ℂ] E)) (a : V →ₗ[ℂ] D (r + 1) R)
      (B : V →ₗ[ℂ] KF (r + 1) (cs.map RealBlock.character)),
      IsRealGKModule (r + 1) ρ π → IsAdmissibleGKModule ρ →
      IsContinuousRepresentation R → Function.Injective a →
      IsSmoothGKIntertwiner ℝ (r + 1) R ρ π a →
      DenseRange ((ε (r + 1) R).toLinearMap.comp a) →
      IsRealStandardEmbedding (r + 1) ρ π (cs.map RealBlock.character) B →
      let es := (cs.map RealCharacterData.inverse).map RealBlock.character
      let Q := NormContinuousDual.representation R
      ∃ T : D (r + 1) (P (r + 1) es) →L[ℂ] D (r + 1) Q,
        (∀ g x, T (DerivativeSmoothVectors.representation (I (r + 1)) (P (r + 1) es) g x) =
          DerivativeSmoothVectors.representation (I (r + 1)) Q g (T x)) ∧
        ∀ x v, ((ε (r + 1) Q) (T x)).val ((ε (r + 1) R) (a v)) =
          RealStandardCompactDirac.haarPairing ((ε (r + 1) (P (r + 1) es)) x).val
            (compactRestriction (cs.map RealBlock.character) ⟨(B v).val, (B v).property.1⟩)

set_option maxHeartbeats 650000 in
theorem realPrincipalSeriesBanachPairing : RealPrincipalSeriesBanachPairingStatement.{uV,uE} := by
  intro hWord r cs hcs V _ _ ρ π E _ _ _ R a B hgk hadm hR haInj ha hDense hB es Q
  let n := r + 1
  let hQ := NormContinuousDual.isContinuousRepresentation R hR
  let : CompleteSpace (NormContinuousDual.space R) := NormContinuousDual.completeSpace R hR
  obtain ⟨t, ht, hpair⟩ := RealPrincipalSeriesTranspose.realPrincipalSeriesTranspose n V ρ π hgk cs B hB
  obtain ⟨e, he, heval⟩ := RealSmoothBanachDual.realSmoothBanachDual n E R V ρ π a hgk hadm hR ha haInj hDense
  let f : KF n es →ₗ[ℂ] D n Q :=
    (smoothKFinite ℝ n Q).subtype.comp (e.toLinearMap.comp t)
  have hf : IsSmoothGKIntertwiner ℝ n Q (realStandardRep n es) (realStandardLie n es) f := by
    constructor
    · intro k u
      change (e (t (realStandardRep n es k u))).val =
        DerivativeSmoothVectors.representation (I n) Q (Unitary.toUnits k) (e (t u)).val
      rw [ht.map_realStandardRep]
      exact he.1 k (t u)
    · intro X u
      change (e (t (realStandardLie n es (1 ⊗ₜ[ℝ] X) u))).val = operator (I n) Q X (e (t u)).val
      rw [ht.map_realStandardLie]
      exact he.2 X (t u)
  have hc : (cs.map RealCharacterData.inverse).length = r + 1 := by simpa only [List.length_map] using hcs
  obtain ⟨T, ⟨hTG, hT⟩, _⟩ :=
    realPrincipalSeriesSmoothExtension_of_wordBound hWord r (cs.map RealCharacterData.inverse) hc Q hQ f hf
  refine ⟨T, hTG, fun x v => ?_⟩
  let j : KF n es → D n (P n es) := fun w => (compactFiniteEquiv es w).val
  have hj : DenseRange j := by
    change Dense (Set.range j)
    rw [show Set.range j = (smoothKFinite ℝ n (P n es) : Set (D n (P n es))) from by
      ext y
      constructor
      · rintro ⟨w, rfl⟩
        exact (compactFiniteEquiv es w).prop
      · intro hy
        obtain ⟨w, hw⟩ := (compactFiniteEquiv es).surjective ⟨y, hy⟩
        exact ⟨w, congrArg Subtype.val hw⟩]
    exact realSmoothCompactFiniteDensity n _ (P n es)
      (RealStandardCompactBanach.isContinuousRepresentation es)
  let l := ContinuousLinearMap.apply ℂ ℂ ((ε n R) (a v))
  let q := haarFunctional n (compactRestriction (cs.map RealBlock.character) ⟨(B v).val, (B v).property.1⟩)
  have hEq := hj.equalizer
    (l.continuous.comp (continuous_subtype_val.comp ((ε n Q).continuous.comp T.continuous)))
    (q.continuous.comp (continuous_subtype_val.comp (ε n (P n es)).continuous))
    (funext fun w => by
      change ((ε n Q) (T (j w))).val ((ε n R) (a v)) = q (((ε n (P n es)) (j w)).val)
      rw [show T (j w) = f w from hT w]
      change ((ε n Q) (e (t w)).val).val ((ε n R) (a v)) = _
      rw [heval, hpair]
      rfl)
  exact congrFun hEq x

end Langlands.Archimedean.RealPrincipalSeriesBanachPairing
