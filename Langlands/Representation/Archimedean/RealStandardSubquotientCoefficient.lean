import Langlands.Representation.Archimedean.StandardQuotientFactorization
import Langlands.Representation.Archimedean.RealReverseTransfer
import Langlands.Representation.Archimedean.RealStrictCharacterLanglandsQuotient

/-! # Matrix coefficients through a common real standard subquotient -/

noncomputable section

open MeasureTheory Matrix Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open scoped TensorProduct MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

open RealReverseTransfer RealPrincipalSeriesDuality PartialJacquet JacquetDual JacquetKernel
  RealStrictCharacterLanglandsQuotient

attribute [local instance] measurableSpaceK
local instance borelSpaceK_subquotient (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

local notation "G" n:max => Langlands.GeneralLinear n ℝ
local notation "K" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Std" n:max ds:max =>
  kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation "Inv" n:max ds:max =>
  kFiniteFunctions (principalSeries ℝ n (dualChar (realPositionCharacter ds))) (unitaryCompact ℝ n)

/-- With the compact actions, a map from a stable subspace into a quotient of a
semisimple module factors through a map between the two ambient modules. -/
private theorem exists_compact_lift {H A B J : Type*} [Group H]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup J] [Module ℂ J]
    {ρA : Representation ℂ H A} {ρB : Representation ℂ H B} {ρJ : Representation ℂ H J}
    [IsSemisimpleModule ℂ[H] ρA.asModule] [IsSemisimpleModule ℂ[H] ρB.asModule]
    (S : Subrepresentation ρA) (q : S.toRepresentation.IntertwiningMap ρJ)
    (p : ρB.IntertwiningMap ρJ) (hp : Function.Surjective p) :
    ∃ T : ρA.IntertwiningMap ρB, ∀ w : S.toSubmodule, p (T w) = q w := by
  let i : S.toRepresentation.IntertwiningMap ρA :=
    S.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl
  let i' := Representation.IntertwiningMap.equivLinearMapAsModule _ _ i
  let p' := Representation.IntertwiningMap.equivLinearMapAsModule _ _ p
  let q' := Representation.IntertwiningMap.equivLinearMapAsModule _ _ q
  obtain ⟨L, hL⟩ := IsSemisimpleModule.extension_property i'
    (show Function.Injective i' from S.toSubmodule.subtype_injective) q'
  obtain ⟨T', hT'⟩ := IsSemisimpleModule.lifting_property p'
    (show Function.Surjective p' from hp) L
  exact ⟨(Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm T', fun w =>
    (LinearMap.congr_fun hT' (i' w)).trans (LinearMap.congr_fun hL w)⟩

variable {n : ℕ} {ds es : List RealBlock} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ρ : Representation ℂ (K n) V}
variable {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
variable {W : Submodule ℂ (Std n ds)}

/-- Transport all matrix coefficients against an inverse-series test that kills the
kernel of a standard presentation to another realization as a standard subquotient. -/
def RealStandardSubquotientCoefficientStatement : Prop :=
  ∀ (n : ℕ) (ds es : List RealBlock) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K n) V)
    (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (W : Submodule ℂ (Std n ds))
    (hW : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W)
    (q : W →ₗ[ℂ] V), IsGKSubquotientMap ρ π hW q →
    ∀ p : Std n es →ₗ[ℂ] V, IsRealStandardIntertwiner n ρ π es p →
      Function.Surjective p →
      ∀ v : Inv n es,
        (∀ y : Std n es, p y = 0 → ∫ κ : unitaryCompact ℝ n,
          (v : G n → ℂ) κ * (y : G n → ℂ) κ ∂haarK n = 0) →
        ∃ u : Inv n ds, ∀ (w : W) (y : Std n es), q w = p y →
          ∀ g : G n, ∫ κ : unitaryCompact ℝ n,
              (u : G n → ℂ) (κ.1 * g) * ((w.1 : Std n ds) : G n → ℂ) κ ∂haarK n =
            ∫ κ : unitaryCompact ℝ n, (v : G n → ℂ) (κ.1 * g) * (y : G n → ℂ) κ ∂haarK n

theorem realStandardSubquotientCoefficient : RealStandardSubquotientCoefficientStatement := by
  intro n ds es V _ _ ρ π W hW q hq p hp hps v hv
  let S : Subrepresentation (realStandardRep n ds) := ⟨W, hW.1⟩
  let qK := q.intertwiningMap_of_isIntertwiningMap S.toRepresentation ρ hq.2.1
  let pK := p.intertwiningMap_of_isIntertwiningMap (realStandardRep n es) ρ hp.map_realStandardRep
  have hdg := isRealGKModule_realStandardModule n ds
  have heg := isRealGKModule_realStandardModule n es
  have : IsSemisimpleModule ℂ[K n] (realStandardRep n ds).asModule :=
    KFiniteDual.isSemisimpleModule hdg.1 hdg.2.1
  have : IsSemisimpleModule ℂ[K n] (realStandardRep n es).asModule :=
    KFiniteDual.isSemisimpleModule heg.1 heg.2.1
  obtain ⟨T, hT⟩ := exists_compact_lift S qK pK hps
  have hTw (w : W) : p (T w) = q w := hT w
  obtain ⟨u, hu, htest⟩ := exists_pairing_transpose_of_rep (isSignedPower ds)
    T.toLinearMap T.isIntertwining v.2
  refine ⟨⟨u, hu⟩, ?_⟩
  have htests (w : W) (y : Std n es) (hwy : q w = p y) :
      ∫ κ : unitaryCompact ℝ n, u κ * (w.1 : G n → ℂ) κ ∂haarK n =
        ∫ κ : unitaryCompact ℝ n, (v : G n → ℂ) κ * (y : G n → ℂ) κ ∂haarK n := by
    have hz : p (T w - y) = 0 := by rw [map_sub, hTw, hwy, sub_self]
    have hev : ∫ κ : unitaryCompact ℝ n,
          (v : G n → ℂ) κ * ((T w - y : Std n es) : G n → ℂ) κ ∂haarK n = 0 := hv _ hz
    simp only [Submodule.coe_sub, Pi.sub_apply, mul_sub] at hev
    rw [integral_sub
      (integrable_mul_of_continuous (continuous_of_mem v.2) (continuous_of_mem_kFiniteFunctions (T w).2))
      (integrable_mul_of_continuous (continuous_of_mem v.2) (continuous_of_mem_kFiniteFunctions y.2))]
      at hev
    exact (htest w).trans (sub_eq_zero.mp hev)
  let μ := (haarK n).map (toUnitaryGroup n)
  have hmc {a b : G n → ℂ} (ha : Continuous a) (hb : Continuous b) (g : G n) :
      MatrixCoefficientAnalytic.matrixCoefficient μ a (b ∘ Unitary.toUnits) g =
        ∫ κ : unitaryCompact ℝ n, a (κ.1 * g) * b κ ∂haarK n := by
    simp only [MatrixCoefficientAnalytic.matrixCoefficient]
    exact integral_map_toUnitaryGroup (f := fun x => a (x * g) * b x)
      ((ha.comp (continuous_id.mul continuous_const)).mul hb)
  have huc := continuous_of_mem hu
  have hvc := continuous_of_mem v.2
  let P (a b : G n → ℂ) : Prop :=
    ∃ (w : W) (y : Std n es), q w = p y ∧ a = (w.1 : G n → ℂ) ∧ b = (y : G n → ℂ)
  have hP a b (hab : P a b) :
      a ∈ kFiniteFunctions (principalSeries ℝ n (realPositionCharacter ds)) (unitaryCompact ℝ n) ∧
      b ∈ kFiniteFunctions (principalSeries ℝ n (realPositionCharacter es)) (unitaryCompact ℝ n) := by
    rcases hab with ⟨w, y, -, rfl, rfl⟩
    exact ⟨mem_kFiniteFunctions_principalSeries w.1.2, mem_kFiniteFunctions_principalSeries y.2⟩
  have hPK (k : G n) (hk : k ∈ unitaryCompact ℝ n) a b (hab : P a b) :
      P (Whittaker.rightTranslation ℂ (G n) k a) (Whittaker.rightTranslation ℂ (G n) k b) := by
    rcases hab with ⟨w, y, hwy, rfl, rfl⟩
    let k' : K n := ⟨(k : Matrix (Fin n) (Fin n) ℝ), hk⟩
    refine ⟨⟨realStandardRep n ds k' w, hW.1 _ _ w.2⟩, realStandardRep n es k' y, ?_, ?_, ?_⟩
    · rw [hq.2.1, hp.map_realStandardRep, hwy]
    · rw [realStandardRep_apply_coe, show Unitary.toUnits k' = k from toUnits_mk hk]
    · rw [realStandardRep_apply_coe, show Unitary.toUnits k' = k from toUnits_mk hk]
  have hPD X a b (hab : P a b) :
      P (rightDerivative (matrixModel ℝ n) X a) (rightDerivative (matrixModel ℝ n) X b) := by
    rcases hab with ⟨w, y, hwy, rfl, rfl⟩
    refine ⟨⟨realStandardLie n ds (1 ⊗ₜ X) w, hW.2 _ _ w.2⟩,
      realStandardLie n es (1 ⊗ₜ X) y, ?_, ?_, ?_⟩
    · rw [hq.2.2, hp.map_realStandardLie, hwy]
    · rw [realStandardLie_one_tmul_apply_coe]
    · rw [realStandardLie_one_tmul_apply_coe]
  have h1 a b (hab : P a b) :
      MatrixCoefficientAnalytic.matrixCoefficient μ a (u ∘ Unitary.toUnits) 1 =
        MatrixCoefficientAnalytic.matrixCoefficient μ b ((v : G n → ℂ) ∘ Unitary.toUnits) 1 := by
    rcases hab with ⟨w, y, hwy, rfl, rfl⟩
    rw [hmc (continuous_of_mem_kFiniteFunctions w.1.2) huc,
      hmc (continuous_of_mem_kFiniteFunctions y.2) hvc]
    simpa only [mul_one, mul_comm] using htests w y hwy
  intro w y hwy g
  have h := matrixCoefficient_eq_of_rel μ _ _ (isSignedPower ds).eq (isSignedPower es).eq
    P hP hPK hPD (huc.comp continuous_unitary_toUnits) (hvc.comp continuous_unitary_toUnits)
    h1 _ _ ⟨w, y, hwy, rfl, rfl⟩ g⁻¹
  rw [hmc (continuous_of_mem_kFiniteFunctions w.1.2) huc,
    hmc (continuous_of_mem_kFiniteFunctions y.2) hvc,
    integral_mul_inv_swap (isSignedPower ds) hu.1 (mem_kFiniteFunctions_principalSeries w.1.2).1,
    integral_mul_inv_swap (isSignedPower es) v.2.1 (mem_kFiniteFunctions_principalSeries y.2).1] at h
  exact h

end Langlands.Archimedean
