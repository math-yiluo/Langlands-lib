import Langlands.BaseChange.CyclicInductionCuspFormMatchingUniverse
import Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftStatement
import Langlands.BaseChange.RestrictionMatrixBaseChange
import Langlands.Representation.RankinSelberg.FieldTransport.Factors
import Langlands.Representation.Unitary.Restriction
import Langlands.Representation.Whittaker.Transport

/-! # Universe transport for nonvanishing cyclic induction lifts -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.ClassFieldTheory.Local (normSubgroup_eq_of_baseAlgEquiv)

universe u v w uV a b

private theorem exists_generic_transport {E L : Type*} [Field E] [Field L]
    [TopologicalSpace E] [TopologicalSpace L] (e : E ≃+* L)
    (he : Continuous e) (he' : Continuous e.symm) {m : ℕ}
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {τ : Representation ℂ (GeneralLinear m E) X} {ρ : Representation ℂ (GeneralLinear m L) Y}
    (B : τ.Equiv (ρ.comp (generalLinearRingEquiv e he he').toMonoidHom))
    (hρ : IsAdmissible ρ)
    (h : ∃ (r : ℕ) (hr : r + 1 = m) (ψ : UnitaryAdditiveCharacter E),
      Whittaker.IsGeneric ψ r (τ.comp (GeneralLinear.reindex (R := E) (finCongr hr)).toMonoidHom)) :
    ∃ (r : ℕ) (hr : r + 1 = m) (ψ' : UnitaryAdditiveCharacter L),
      Whittaker.IsGeneric ψ' r (ρ.comp (GeneralLinear.reindex (R := L) (finCongr hr)).toMonoidHom) := by
  obtain ⟨r, hr, ψ, hψ⟩ := h
  subst m
  change Whittaker.IsGeneric ψ r τ at hψ
  let ψ' := ψ.comapSurjective e.symm.toAddMonoidHom he' e.symm.surjective
  have hψ' (x : E) : ψ' (e x) = ψ x := by
    change ψ (e.symm (e x)) = ψ x
    rw [e.symm_apply_apply]
  have hgen := (Whittaker.isGeneric_iff_of_equiv ψ r B).mp hψ
  refine ⟨r, rfl, ψ', ?_⟩
  change Whittaker.IsGeneric ψ' r ρ
  refine ⟨(isIrreducible_comp_continuousMulEquiv_iff ρ (generalLinearRingEquiv e he he')).mp hgen.1,
    hρ, ?_⟩
  obtain ⟨ℓ, hℓ⟩ := hgen.2.2
  let C := RankinSelberg.FieldTransport.glFunctionalEquiv e he he' hψ' r ρ
  exact ⟨C ℓ, hℓ⟩

private theorem basisUnderRingEquiv_apply_sameBase
    {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L] {d : ℕ}
    (e : E ≃ₐ[F] L) (basis : Module.Basis (Fin d) F E) (i : Fin d) :
    e (basis i) = (basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv (fun y => e.commutes y) basis) i := by
  let basis' := basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv (fun y => e.commutes y) basis
  apply basis'.repr.injective
  ext j
  have h : basis'.repr (e (basis i)) j = basis.repr (basis i) j :=
    basisUnderRingEquiv_repr_apply (RingEquiv.refl F) e.toRingEquiv (fun y => e.commutes y) basis _ _
  change basis'.repr (e (basis i)) j = basis'.repr (basis' i) j
  rw [h, Module.Basis.repr_self, Module.Basis.repr_self]

private theorem areKappaMatching_pushforwardUpper
    {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [IsModuleTopology F E]
    [TopologicalSpace L] [IsTopologicalRing L] [T2Space L] [IsModuleTopology F L]
    {m d : ℕ} [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear m L)] [BorelSpace (GeneralLinear m L)]
    (e : E ≃ₐ[F] L) (he : Continuous e) (he' : Continuous e.symm)
    (basis : Module.Basis (Fin d) F E) (σ : E ≃ₐ[F] E) (κ : Fˣ →* Circle) (x : E)
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ) :
    let c := generalLinearRingEquiv (n := m) e.toRingEquiv he he'
    AreKappaMatching basis κ σ x μG μH φ f →
      AreKappaMatching (basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv (fun y => e.commutes y) basis)
        κ (e.autCongr σ) (e x) μG (μH.map c) φ (f ∘ c.symm) := by
  intro c h
  let basis' := basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv (fun y => e.commutes y) basis
  have hb : basisUnderRingEquiv (RingEquiv.refl F) e.symm.toRingEquiv
      (fun y => e.symm.commutes y) basis' = basis := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    rw [← basisUnderRingEquiv_apply_sameBase e.symm basis', ← basisUnderRingEquiv_apply_sameBase e basis,
      e.symm_apply_apply]
  let c' := generalLinearRingEquiv (n := m) e.symm.toRingEquiv he' he
  have hc : (c' : GeneralLinear m L → GeneralLinear m E) = c.symm :=
    funext <| fun g => Matrix.GeneralLinearGroup.ext fun _ _ => rfl
  have hMap : (μH.map c).map c.symm = μH := by
    have hm : Measurable (c : GeneralLinear m E → GeneralLinear m L) :=
      c.continuous.measurable
    have hm' : Measurable (c.symm : GeneralLinear m L → GeneralLinear m E) :=
      c.symm.continuous.measurable
    rw [Measure.map_map hm' hm,
      show c.symm ∘ c = id from funext c.symm_apply_apply, Measure.map_id]
  have hσ : e.symm.autCongr (e.autCongr σ) = σ := e.autCongr.symm_apply_apply σ
  have h' := areKappaMatching_pullbackUpper e.symm he' he basis' (e.autCongr σ) κ (e x)
    μG (μH.map c) φ f
  dsimp only at h'
  rw [hb, hσ, e.symm_apply_apply, hc, hMap] at h'
  exact h' h

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_nonarchimedean

/-- The nonvanishing lift premise is independent of the upper field and upper
representation universes, with the lift carrier universe fixed. -/
abbrev CyclicInductionNonvanishingLiftUniverseStatement : Prop :=
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{u, v, uV, a} →
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{u, w, uV, b}

set_option maxHeartbeats 1500000 in
/-- Move the inducing representation to an isomorphic local field and retain
the entire lower lift and its nonvanishing tests. -/
theorem cyclicInductionNonvanishingLift_of_upperUniverses :
    CyclicInductionNonvanishingLiftUniverseStatement.{u, v, w, uV, a, b} := by
  intro hLift F _ _ _ _ _ E _ _ _ _ _ _ _ σ d m hcyc hm κ hκ hNorm basis x hx heig
    X _ _ τ hτ hunit hgen
  obtain ⟨L, _, _, _, _, _, _, _, e, he, he'⟩ := exists_equiv_localFieldModel.{u, w, v} F E
  let c := generalLinearRingEquiv (n := m) e.toRingEquiv he he'
  obtain ⟨S, hS, ⟨B⟩⟩ := exists_admissible_on_equivalentGroup.{w, v, b, a} c τ hτ
  let ρ := S.representation
  have hCancel : (ρ.comp c.toMonoidHom).comp c.symm.toMonoidHom = ρ := by
    apply MonoidHom.ext
    intro g
    change ρ (c (c.symm g)) = ρ g
    rw [c.apply_symm_apply]
  have hunit' : IsUnitarizable ρ :=
    hCancel ▸ ((isUnitarizable_iff_of_equiv B).mp hunit).comp c.symm.toMonoidHom
  have hgen' := exists_generic_transport e.toRingEquiv he he' B hS hgen
  let σ' := e.autCongr σ
  let basis' := basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv (fun y => e.commutes y) basis
  have hNorm' : κ.ker = LocalClassField.normSubgroup F L :=
    hNorm.trans (normSubgroup_eq_of_baseAlgEquiv F E L e)
  have hx' : e x ≠ 0 := (map_ne_zero e).mpr hx
  have heig' : σ' (e x) = (-1) ^ (m * (d - 1)) * e x := by
    change e (σ (e.symm (e x))) = _
    rw [e.symm_apply_apply, heig]
    simp only [map_mul, map_pow, map_neg, map_one]
  have hModel := hLift F L σ' d m (hcyc.autCongr e) hm κ hκ hNorm' basis' (e x) hx' heig'
    S ρ hS hunit' hgen'
  obtain ⟨V, iV, mV, π, hπ, A, z, hK, hNV⟩ := hModel
  refine ⟨V, iV, mV, π, hπ, A, z, ⟨hK.1, hK.2.1, ?_⟩, hNV⟩
  intro μG _ μH _ φ f hφ hf hMatch
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  let : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m E) := borel _
  let : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m L) := borel _
  let : BorelSpace (GeneralLinear m L) := ⟨rfl⟩
  let μH' := μH.map c
  have : μH'.IsHaarMeasure := c.isHaarMeasure_map μH
  let f' := Hecke.TestFunction.pullback c.symm.toHomeomorph f
  have hRestrict (g : GeneralLinear m E) :
      restrictionEmbedding basis' m (c g) = restrictionEmbedding basis m g := by
    have hb (i : Fin d) : e.toRingHom (basis i) = basis' i :=
      basisUnderRingEquiv_apply_sameBase e basis i
    have h := restrictionOver_map basis basis' (RingEquiv.refl F).toRingHom e.toRingHom hb
      (basisUnderRingEquiv_repr_apply (RingEquiv.refl F) e.toRingEquiv (fun y => e.commutes y) basis) g
    exact h.trans (Matrix.GeneralLinearGroup.ext fun _ _ => rfl)
  have hf' (g : GeneralLinear m L) (hg : f' g ≠ 0) :
      IsRegularSemisimple (restrictionEmbedding basis' m g) := by
    obtain ⟨g₀, rfl⟩ := c.surjective g
    rw [hRestrict]
    apply hf g₀
    change f (c.symm (c g₀)) ≠ 0 at hg
    rwa [c.symm_apply_apply] at hg
  have hMatch' : AreKappaMatching basis' κ σ' (e x) μG μH' φ f' :=
    areKappaMatching_pushforwardUpper e he he' basis σ κ x μG μH φ f hMatch
  have hEq : Hecke.TestFunction.pullback c.toHomeomorph f' = f := by
    apply Hecke.TestFunction.ext
    intro g
    change f (c.symm (c g)) = f g
    rw [c.symm_apply_apply]
  have hChar := distribution_pullback_of_equiv c μH B hτ hS f'
  rw [hEq] at hChar
  exact (hK.2.2 μG μH' φ f' hφ hf' hMatch').trans (congrArg (z * ·) hChar.symm)

end Langlands.BaseChange
