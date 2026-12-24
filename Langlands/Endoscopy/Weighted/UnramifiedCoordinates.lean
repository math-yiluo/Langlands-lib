import Langlands.Endoscopy.Weighted.UnramifiedDisc
import Langlands.Endoscopy.Weighted.UnramifiedSeries
import Langlands.Endoscopy.Weighted.TameStage

/-! # Power-series coordinates on covering unramified stages -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PrimeDescent.UnramifiedStage
open ValuativeRel LocalField LocalGalois LocalGalois.Separable

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
    (Q : UnramifiedStage F) {π : UnramifiedQuotient F Γ}

local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

theorem residue_degree [Algebra 𝓀[F] 𝓀[Q.K]] :
    Module.finrank 𝓀[F] 𝓀[Q.K] = Module.finrank F Q.K := by
  have hq : 1 < Nat.card 𝓀[F] := by
    have : 0 < Nat.card 𝓀[F] - 1 := by rw [← Nat.card_units]; exact Nat.card_pos
    omega
  apply Nat.pow_right_injective hq
  exact (Module.natCard_eq_pow_finrank (K := 𝓀[F]) (V := 𝓀[Q.K])).symm.trans Q.residue

theorem integral_iff (x : Q.K) : 0 ≤ ν (x : Ω) ↔ x ∈ 𝒪[Q.K] := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  rw [← mem_sepClosureIntegers_iff_addValuation]
  change spectralNorm F Ω (Q.K.val x) ≤ 1 ↔ _
  rw [spectralNorm, minpoly.algHom_eq Q.K.val Q.K.val.injective, ← spectralNorm]
  let : (spectralValuation F Q.K).Compatible := Valuation.Compatible.ofValuation _
  change spectralValuation F Q.K x ≤ 1 ↔ ValuativeRel.valuation Q.K x ≤ 1
  exact (spectralValuation F Q.K).vle_one_iff.symm.trans (ValuativeRel.valuation Q.K).vle_one_iff

variable {Q}

/-- The embedding of the disc into the chosen separable closure. -/
def discMap {t : F} (B : LocalDisc (algebraMap F Q.K t)) : PowerSeries 𝓀[Q.K] →+* Ω :=
  Q.K.val.toRingHom.comp ((algebraMap ↥𝒪[Q.K] Q.K).comp B.e.toRingHom)

theorem discMap_apply {t : F} (B : LocalDisc (algebraMap F Q.K t)) (x : PowerSeries 𝓀[Q.K]) :
    discMap B x = Q.K.val (B.e x) := rfl

theorem Covers.exists_series (h : Q.Covers π) (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ (_ : Algebra 𝓀[F] F) (_ : Algebra 𝓀[F] (SeparableClosure F))
      (_ : IsScalarTower 𝓀[F] F (SeparableClosure F)) (_ : Algebra 𝓀[F] 𝓀[Q.K]),
      Nonempty (UnramifiedSeries π 𝓀[F] 𝓀[Q.K]) := by
  let t := LocalField.uniformizer F
  have ht : FML.ord F t = 1 := LocalField.ord_uniformizer F
  have ht' : FML.ord Q.K (algebraMap F Q.K t) = 1 := (Q.ord _).trans ht
  let : CharP Q.K p := charP_of_injective_algebraMap (algebraMap F Q.K).injective p
  obtain ⟨A⟩ := LocalDisc.nonempty p ht
  obtain ⟨B⟩ := LocalDisc.nonempty p ht'
  let j := algebraMap ↥𝒪[F] ↥𝒪[Q.K]
  let : IsLocalHom j := by unfold j; infer_instance
  let : Algebra 𝓀[F] 𝓀[Q.K] := (IsLocalRing.ResidueField.map j).toAlgebra
  let : Algebra 𝓀[F] F := A.constants.toAlgebra
  let : Algebra 𝓀[F] Ω := ((algebraMap F Ω).comp A.constants).toAlgebra
  let : IsScalarTower 𝓀[F] F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hj : (j (A.e PowerSeries.X) : Q.K) = algebraMap F Q.K t :=
    congrArg (algebraMap F Q.K) A.parameter
  let e : PowerSeries 𝓀[Q.K] →ₐ[𝓀[F]] Ω :=
    { discMap B with
      commutes' := fun a => by
        rw [PowerSeries.algebraMap_apply]
        have hh := A.natural B j hj (PowerSeries.C a)
        rw [PowerSeries.map_C] at hh
        change Q.K.val (B.e (PowerSeries.C (IsLocalRing.ResidueField.map j a))) = _
        rw [← hh]
        rfl }
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨e, ?_, ?_, ?_, ?_,
    Q.frobeniusLift, ?_, ?_⟩⟩
  · exact fun _ _ he => B.e.injective (Subtype.ext (Q.K.val.injective he))
  · exact fun f => (Q.integral_iff _).mpr (B.e f).property
  · change ν (Q.K.val (B.e PowerSeries.X)) = _
    rw [B.parameter, AlgHom.commutes]
    simpa using algebraicExtensionAddValuation_base_of_ord_eq F Ω (n := 1) ht
  · intro x hx hx'
    have hm : x ∈ Q.K := h ((IntermediateField.mem_fixedField_iff _ _).mpr hx')
    let y : Q.K := ⟨x, hm⟩
    let z : 𝒪[Q.K] := ⟨y, (Q.integral_iff y).mp hx⟩
    refine ⟨B.e.symm z, ?_⟩
    change Q.K.val (B.e (B.e.symm z)) = x
    rw [RingEquiv.apply_symm_apply]
    rfl
  · intro f
    change Q.frobeniusLift ((B.e f : Q.K) : Ω) = _
    rw [← AlgEquiv.restrictNormal_apply Q.K, Q.restrict_frobeniusLift, Q.frobenius_disc B]
    rfl
  · intro τ
    obtain ⟨m, hm, he⟩ := h.powers τ
    exact ⟨m, hm, fun f => he (B.e f)⟩

end Langlands.Endoscopy.Weighted.PrimeDescent.UnramifiedStage
