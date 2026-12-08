import Langlands.Shimura.PEL.HarrisKottwitzIntegralTraitTorsor

/-! # Tame quotient actions on integral normal level covers -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.CompactOpenLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.Coefficients Langlands.GaloisRepresentation
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime]
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)
variable {U V : SmallTameLevel D p}

local notation "split" => cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero
local notation "wide" U:arg => Kp.smallProductLevelFunctor.obj U

private def tameInsertion : U.obj.subgroup →* (wide U).obj.subgroup :=
  ((awayHom split).comp U.obj.subgroup.subtype).codRestrict (wide U).obj.subgroup
    (fun g => awayHom_mem_transport_symm_prod split Kp.dividingLevel g.property)

variable [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]

private local instance : ((wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal :=
  smallProductLevel_normal Kp

local notation "N" => V.obj.subgroup.subgroupOf U.obj.subgroup
local notation "Nfull" => (wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup
local notation "Gt" => U.obj.subgroup ⧸ N
local notation "Gfull" => SmallCMResidualGroup D (wide U) (wide V)

omit [IsCMField F] [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] in
private theorem tameInsertion_mem (g : U.obj.subgroup) :
    tameInsertion Kp g ∈ Nfull ↔ g ∈ N := by
  change ((split (awayHom split g.1)).1 ∈ Kp.dividingLevel.subgroup ∧
    (split (awayHom split g.1)).2 ∈ V.obj.subgroup) ↔ g.1 ∈ V.obj.subgroup
  rw [awayHom_apply, ContinuousMulEquiv.apply_symm_apply]
  exact and_iff_right Kp.dividingLevel.subgroup.one_mem

private def tameResidualToProduct : Gt →* Gfull :=
  QuotientGroup.map N Nfull (tameInsertion Kp) (fun g hg => (tameInsertion_mem Kp g).2 hg)

omit [IsCMField F] in
private theorem tameResidualToProduct_bijective :
    Function.Bijective (tameResidualToProduct (U := U) (V := V) Kp) := by
  constructor
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y =>
        change QuotientGroup.mk (tameInsertion Kp x) = QuotientGroup.mk (tameInsertion Kp y) at hab
        rw [QuotientGroup.eq_iff_div_mem, ← map_div] at hab
        exact QuotientGroup.eq_iff_div_mem.mpr ((tameInsertion_mem Kp (x / y)).1 hab)
  · intro a
    induction a using QuotientGroup.induction_on with
    | H x =>
      have hx := (mem_transport_symm_prod (e := split)).mp x.property
      let y : U.obj.subgroup := ⟨(split x.1).2, hx.2⟩
      refine ⟨QuotientGroup.mk y, ?_⟩
      change QuotientGroup.mk (tameInsertion Kp y) = QuotientGroup.mk x
      rw [QuotientGroup.eq_iff_div_mem]
      change (split (awayHom split y.1 / x.1)).1 ∈ Kp.dividingLevel.subgroup ∧
        (split (awayHom split y.1 / x.1)).2 ∈ V.obj.subgroup
      rw [map_div, awayHom_apply, ContinuousMulEquiv.apply_symm_apply, Prod.fst_div, Prod.snd_div, one_div]
      change _ ∧ (split x.1).2 / (split x.1).2 ∈ V.obj.subgroup
      rw [div_self']
      exact ⟨Kp.dividingLevel.subgroup.inv_mem hx.1, V.obj.subgroup.one_mem⟩

/-- Insertion at the identity of the fixed hyperspecial group identifies the
tame quotient with the quotient of the full product levels. -/
def cmTameResidualEquiv : Gt ≃* Gfull :=
  MulEquiv.ofBijective (tameResidualToProduct Kp) (tameResidualToProduct_bijective Kp)

omit [IsCMField F] in
private theorem cmTameResidualEquiv_mk (g : U.obj.subgroup) :
    cmTameResidualEquiv (V := V) Kp (QuotientGroup.mk g) =
      QuotientGroup.mk (tameInsertion Kp g) := rfl

variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (v : Global.FinitePlace F) [v.asIdeal.LiesOver (rationalPrimePlace p).asIdeal]
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)
variable (hVU : V.obj.subgroup ≤ U.obj.subgroup)

local notation "models" => cmIntegralTraitTower hRep v
local notation "X" => ((models).obj U).left
local notation "Y" => ((models).obj V).left
local notation "genericInclusion" => cmIntegralTraitGenericInclusion hRep v Kp dualityNaturality
  existence geometry hGen q V
local notation "normalTorsor" => cmIntegralTraitNormalTorsor hRep hEtale v Kp dualityNaturality
  existence geometry hGen q hRigid hVU
local notation "tameArrow" g:arg =>
  ObjectProperty.homMk (normalInverseArrow U.obj V.obj hVU g)
local notation "schemes" => cmSchemeTower D C P.preservation P.composition P.unitCoherence P.associativity
  P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
  P.polarizationBaseChange compatibility h torsionFiniteEtale q

/-- The normal finite étale level cover with the action of the tame quotient. -/
def cmIntegralTraitTameTorsor : Action (X).Etale Gt :=
  (Action.res (X).Etale (cmTameResidualEquiv Kp).toMonoidHom).obj normalTorsor

local notation "tameTorsor" => cmIntegralTraitTameTorsor Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid hVU

theorem cmIntegralTraitTameTorsor_isFiniteGeometricTorsor :
    IsFiniteGeometricTorsor X tameTorsor := by
  obtain ⟨hFin, hMap, hSurj, hFree⟩ :=
    cmIntegralTraitNormalTorsor_isFiniteGeometricTorsor hRep hEtale v Kp dualityNaturality
      existence geometry hGen q hRigid hVU
  let e := cmTameResidualEquiv (U := U) (V := V) Kp
  refine ⟨Finite.of_injective e e.injective, hMap, hSurj, ?_⟩
  intro Ω _ _ a b hab
  obtain ⟨g, hg, hUnique⟩ := hFree Ω a b hab
  refine ⟨e.symm g, ?_, fun k hk =>
    e.injective ((hUnique (e k) hk).trans (e.apply_symm_apply g).symm)⟩
  change a ≫ ((normalTorsor).ρ (e (e.symm g))).asHom.left = b
  rw [e.apply_symm_apply]
  exact hg

/-- The deck action at a tame representative is inverse translation on the
represented normal tame level. -/
theorem cmIntegralTraitTameTorsor_ρ_mk (g : U.obj.subgroup) :
    ((tameTorsor).ρ (QuotientGroup.mk g)).asHom.left = ((models).map (tameArrow g)).left := by
  change cmIntegralTraitNormalDeck hRep v Kp hVU
    (cmTameResidualEquiv Kp (QuotientGroup.mk g)) = _
  rw [cmTameResidualEquiv_mk]
  let γ : Gfull := QuotientGroup.mk (tameInsertion Kp g)
  change cmIntegralTraitNormalDeck hRep v Kp hVU γ = _
  have := cmIntegralTraitTower_smooth hRep v V
  have : IsSeparated ((models).obj V).hom :=
    MorphismProperty.pullback_snd (P := @IsSeparated) _ _
      ((hRep V.obj V.property).2 (cmIntegralRepresentation hRep V)).2.1
  have : IsReduced Y :=
    SmoothReducedBase.isReduced_of_smooth_over_spec _ _ ((models).obj V).hom
  have : IsDominant genericInclusion :=
    ⟨TraitModel.dense_range_of_isPullback
      (cmIntegralTraitGenericInclusion_isPullback hRep v Kp dualityNaturality existence geometry
        hGen q V)⟩
  refine ext_of_isDominant_of_isSeparated ((models).obj V).hom ?_ genericInclusion ?_
  · exact (cmIntegralTraitNormalDeck_over hRep v Kp hVU γ).trans (Over.w _).symm
  · rw [cmIntegralTraitNormalDeck_generic hRep v Kp dualityNaturality existence geometry hGen q
      hRigid hVU γ, cmIntegralTraitGenericInclusion_naturality, Functor.comp_map]
    change ((schemes).map (smallCMNormalInverseArrow D (wide U) (wide V)
      (smallProductLevel_le Kp hVU) (tameInsertion Kp g))) ≫ genericInclusion =
        (schemes).map (Kp.smallProductLevelFunctor.map (tameArrow g)) ≫ genericInclusion
    rw [← cmSmallTameNormalInverseArrow_map_eq Kp hVU schemes
      (fun f hf => cmSchemeTower_map_eq_id_of_mem D C P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
        P.polarizationBaseChange compatibility h torsionFiniteEtale q f hf)]
    have hArrow : cmSmallTameNormalInverseArrow Kp hVU (tameInsertion Kp g) = tameArrow g := by
      apply ObjectProperty.hom_ext
      apply CompactOpenLevel.Arrow.ext
      change ((split (awayHom split g.1)).2)⁻¹ = g.1⁻¹
      rw [awayHom_apply, ContinuousMulEquiv.apply_symm_apply]
    rw [hArrow]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
