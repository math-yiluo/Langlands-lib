import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.Archimedean.RealSmoothRestrictionComparison
import Langlands.Representation.Archimedean.RealSmoothQuotientComparison
import Langlands.Representation.Archimedean.RealLeviDuality

/-! # Extension of smooth comparison across real Harish-Chandra submodules -/

noncomputable section

open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors RealSmoothCompactFiniteMap Topology

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV uE uF

variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

local notation "I" => matrixModel ℝ n
local notation "G" => Langlands.GeneralLinear n ℝ
local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation "L" => ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ
local notation:max "D" R:max => DerivativeSmoothVectors I R
local notation:max "KF" R:max => smoothKFinite ℝ n R

/-- Every injective smooth comparison from a Banach realization of the given
module which is onto on compact-finite vectors is surjective. -/
def RealSmoothComparison (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (R : G →* (E →L[ℂ] E)) (S : G →* (F →L[ℂ] F)),
    IsContinuousRepresentation R → IsContinuousRepresentation S →
      ∀ (e : V →ₗ[ℂ] D R), Function.Injective e → e.range = KF R → IsSmoothGKIntertwiner ℝ n R ρ π e →
        ∀ (T : D R →L[ℂ] D S), Function.Injective T →
          (∀ g x, T (representation I R g x) = representation I S g (T x)) →
          (∀ y ∈ KF S, ∃ x ∈ KF R, T x = y) → Function.Surjective T

variable {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

section Realizations

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {R : Langlands.GeneralLinear n ℝ →* (E →L[ℂ] E)} {S : Langlands.GeneralLinear n ℝ →* (F →L[ℂ] F)}

omit [CompleteSpace E] [CompleteSpace F] in
private theorem comparison_realization_of_closed_inclusion
    (hR : IsContinuousRepresentation R) (hS : IsContinuousRepresentation S)
    (e : V →ₗ[ℂ] D S) (hei : Function.Injective e) (he : IsSmoothGKIntertwiner ℝ n S ρ π e)
    (J : D R →L[ℂ] D S) (hJi : Function.Injective J)
    (hJK : (KF R).map J.toLinearMap = e.range)
    (hJG : ∀ g x, J (representation I R g x) = representation I S g (J x)) :
    ∃ a : V →ₗ[ℂ] D R, Function.Injective a ∧ a.range = KF R ∧ IsSmoothGKIntertwiner ℝ n R ρ π a := by
  have hm (x : V) : e x ∈ J.toLinearMap.range := by
    have hx : e x ∈ (KF R).map J.toLinearMap := hJK.symm ▸ e.mem_range_self x
    obtain ⟨v, _, hv⟩ := hx
    exact ⟨v, hv⟩
  let q := LinearEquiv.ofInjective J.toLinearMap hJi
  let a := q.symm.toLinearMap.comp (e.codRestrict J.toLinearMap.range hm)
  have ha (x : V) : J (a x) = e x := congrArg Subtype.val (q.apply_symm_apply (e.codRestrict _ hm x))
  refine ⟨a, fun x y hxy => hei ((ha x).symm.trans ((congrArg J hxy).trans (ha y))), ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      have hx : J (a x) ∈ (KF R).map J.toLinearMap := (ha x).symm ▸ (hJK.symm ▸ e.mem_range_self x)
      obtain ⟨w, hw, heq⟩ := hx
      exact (hJi heq) ▸ hw
    · intro hv
      have hjv : J v ∈ e.range := hJK ▸ Submodule.mem_map_of_mem hv
      obtain ⟨x, hx⟩ := hjv
      exact ⟨x, hJi ((ha x).trans hx)⟩
  · refine ⟨fun k x => hJi ?_, fun X x => hJi ?_⟩
    · rw [ha, hJG, ha]
      exact he.1 k x
    · rw [ha, smoothUnitsIntertwinerLie (Matrix (Fin n) (Fin n) ℝ) E F R S hR hS J hJG, ha]
      exact he.2 X x

/-- A smooth quotient whose kernel pulls back to a stable algebraic subspace
realizes the corresponding algebraic quotient on compact-finite vectors. -/
theorem realSmoothQuotientRealization
    (hR : IsContinuousRepresentation R) (hS : IsContinuousRepresentation S)
    (e : V →ₗ[ℂ] D R) (he : IsSmoothGKIntertwiner ℝ n R ρ π e) (hE : e.range = KF R)
    (W : Submodule ℂ V) (hW : IsGKSubmodule ρ π W)
    (P : D R →L[ℂ] D S) (hPs : Function.Surjective P)
    (hPG : ∀ g x, P (representation I R g x) = representation I S g (P x))
    (hPK : ∀ v, P (e v) = 0 ↔ v ∈ W) :
    ∃ a : (V ⧸ W) →ₗ[ℂ] D S, Function.Injective a ∧ a.range = KF S ∧
      IsSmoothGKIntertwiner ℝ n S (ρ.quotient W hW.1) (RealLeviDuality.quotLie π W hW.2) a := by
  let a := W.liftQ (P.toLinearMap.comp e) (fun x hx => (hPK x).mpr hx)
  have ha (x : V) : a (Submodule.Quotient.mk x) = P (e x) := rfl
  refine ⟨a, ?_, ?_, ?_⟩
  · intro v w hvw
    obtain ⟨x, rfl⟩ := W.mkQ_surjective v
    obtain ⟨y, rfl⟩ := W.mkQ_surjective w
    change P (e x) = P (e y) at hvw
    apply sub_eq_zero.mp
    rw [← map_sub]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply (hPK (x - y)).mp
    rw [map_sub, map_sub, hvw, sub_self]
  · ext y
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := W.mkQ_surjective q
      have hx : e x ∈ KF R := hE ▸ e.mem_range_self x
      exact (compactFiniteMap P (fun k v => hPG (Unitary.toUnits k) v) ⟨e x, hx⟩).property
    · intro hy
      obtain ⟨x, hx, hPx⟩ := realSmoothCompactFiniteLifting n E F R S P hR hS hPs
        (fun k v => hPG (Unitary.toUnits k) v) y hy
      obtain ⟨v, rfl⟩ : x ∈ e.range := hE.symm ▸ hx
      exact ⟨Submodule.Quotient.mk v, hPx⟩
  · refine ⟨fun k q => ?_, fun X q => ?_⟩
    · obtain ⟨v, rfl⟩ := W.mkQ_surjective q
      change P (e (ρ k v)) = _
      rw [he.1, hPG]
      rfl
    · obtain ⟨v, rfl⟩ := W.mkQ_surjective q
      change P (e (π (1 ⊗ₜ X) v)) = _
      rw [he.2, smoothUnitsIntertwinerLie (Matrix (Fin n) (Fin n) ℝ) E F R S hR hS P hPG]
      rfl

end Realizations

/-- Smooth comparison for a Harish-Chandra submodule and its quotient implies
smooth comparison for the original module. -/
def RealSmoothComparisonExtensionStatement : Prop :=
  IsRealGKModule n ρ π → IsAdmissibleGKModule ρ →
  ∀ (W : Submodule ℂ V) (hW : IsGKSubmodule ρ π W),
    let CW : Subrepresentation ρ := ⟨W, hW.1⟩
    RealSmoothComparison.{uV, uE, uF} CW.toRepresentation (BGChase.restrictLie π W hW.2) →
    RealSmoothComparison.{uV, uE, uF} (ρ.quotient W hW.1) (RealLeviDuality.quotLie π W hW.2) →
    RealSmoothComparison.{uV, uE, uF} ρ π

set_option maxHeartbeats 1600000 in
theorem realSmoothComparisonExtension : RealSmoothComparisonExtensionStatement (ρ := ρ) (π := π) := by
  intro hGK hadm W hW CW hsub hquot E _ _ _ F _ _ _ R S hR hS e hei hE he T hTi hTG hTF
  let eW := e.comp W.subtype
  have hGKsub := realGKSubmodule hGK hadm W hW
  have hEW : IsSmoothGKIntertwiner ℝ n R CW.toRepresentation (BGChase.restrictLie π W hW.2) eW :=
    ⟨fun k x => he.1 k x, fun X x => he.2 X x⟩
  obtain ⟨hU, hW₀, hR₀, hS₀, J, J', A, hJ, hJ', hJR, hJR', hJK, hJK', hJG, hJG',
    hA, hAi, hAG, hAK, hAR⟩ := realSmoothRestrictionComparison (V := W) R S hR hS
      CW.toRepresentation (BGChase.restrictLie π W hW.2) hGKsub.1 hGKsub.2 eW
      (hei.comp Subtype.val_injective) hEW T hTi hTG
  obtain ⟨a, hai, har, ha⟩ := comparison_realization_of_closed_inclusion hR₀ hR eW
    (hei.comp Subtype.val_injective) hEW J hJ.injective hJK hJG
  have hAs := hsub _ _ _ _ hR₀ hS₀ a hai har ha A hAi hAG hAK
  let Z := J.toLinearMap.range
  let Z' := J'.toLinearMap.range
  have hZ (g : G) (x : D R) (hx : x ∈ Z) : representation I R g x ∈ Z := by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨_, hJG g v⟩
  have hZ' (g : G) (y : D S) (hy : y ∈ Z') : representation I S g y ∈ Z' := by
    obtain ⟨v, rfl⟩ := hy
    exact ⟨_, hJG' g v⟩
  have hTZ : Z.map T.toLinearMap = Z' := by
    change J.toLinearMap.range.map T.toLinearMap = J'.toLinearMap.range
    rw [hJR, hJR']
    exact hAR hAs
  obtain ⟨hRP, hSQ, P, Q, B, hPs, hPk, hPG, hQs, hQk, hQG, hB, hBi, hBG, hBK, hBs⟩ :=
    realSmoothQuotientComparison R S hR hS T hTi hTG hTF Z Z' hJ.isClosed_range hJ'.isClosed_range hZ hZ' hTZ
  have hPE (v : V) : P (e v) = 0 ↔ v ∈ W := by
    change e v ∈ P.toLinearMap.ker ↔ v ∈ W
    rw [hPk]
    constructor
    · rintro ⟨x, hx⟩
      have heK : e v ∈ KF R := hE ▸ e.mem_range_self v
      have hxK : x ∈ smoothKFinite ℝ n _ :=
        (mem_compactFinite_iff_of_injective J (fun k u => hJG (Unitary.toUnits k) u) hJ.injective x).mp
          (show J x ∈ KF R by rw [show J x = e v from hx]; exact heK)
      have hWv : e v ∈ eW.range := hJK ▸ (show e v ∈ (smoothKFinite ℝ n _).map J.toLinearMap from ⟨x, hxK, hx⟩)
      obtain ⟨w, hw⟩ := hWv
      exact (hei (show e w.val = e v from hw)) ▸ w.property
    · intro hv
      change e v ∈ J.toLinearMap.range
      rw [hJR]
      exact Submodule.le_topologicalClosure _ ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨q, hqi, hqr, hq⟩ := realSmoothQuotientRealization hR hRP e he hE W hW P hPs hPG hPE
  exact hBs.mp (hquot _ _ _ _ hRP hSQ q hqi hqr hq B hBi hBG hBK)

end Langlands.Archimedean
