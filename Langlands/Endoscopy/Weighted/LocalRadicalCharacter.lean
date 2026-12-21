import Langlands.Endoscopy.Weighted.LocalParabolicFactor
import Langlands.Endoscopy.Weighted.LocalHeightWeightProof
import Langlands.GroupScheme.Dynamic.IwasawaDeterminantSignProof
import Langlands.GroupScheme.Dynamic.CentralizerDeterminantRestriction
import Langlands.GroupScheme.Dynamic.BaseRepresentabilityProof
import Langlands.GroupScheme.Dynamic.SemidirectBaseChange
import Langlands.GroupScheme.Lie.DeterminantWeightGalois

/-! # The radical determinant on a rational local chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

namespace LocalLevi

private theorem adjoint_baseChange {T T' : Scheme.{u}} (f : T' ⟶ T)
    {G Z U : GroupScheme T} {χ : (Gm T).toGrp ⟶ G} {iZ : Z ⟶ G} {iU : U ⟶ G}
    (hZ : (Dynamic.centralizer χ).IsRepresentedBy iZ)
    (hU : (Dynamic.unipotent χ).IsRepresentedBy iU) :
    (Dynamic.centralizerAdjointAction hZ hU).baseChange f =
      Dynamic.centralizerAdjointAction (Dynamic.isRepresentedBy_centralizer_baseChange f χ hZ)
        (Dynamic.isRepresentedBy_unipotent_baseChange f hU) := by
  apply Dynamic.eq_centralizerAdjointAction
  intro X m n
  apply (baseChangePointsEquiv f G X).injective
  rw [baseChangePointsEquiv_comp, AutomorphicAction.baseChangePointsEquiv_act,
    Dynamic.centralizerAdjointAction_act_comp, map_mul, map_mul, map_inv,
    baseChangePointsEquiv_comp, baseChangePointsEquiv_comp]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    (C : LocalLevi π ρ S) (a : Fin (C.parabolics.n + 1))

/-- A representative of the chart radical over the local field. -/
structure RadicalModel where
  U : GroupScheme (Spec (CommRingCat.of F))
  iU : U ⟶ C.G
  [aff : IsAffineHom U.X.hom]
  [ft : LocallyOfFiniteType U.X.hom]
  rep : (Dynamic.unipotent (C.torusMap (C.chartVector a))).IsRepresentedBy iU

attribute [instance] RadicalModel.aff RadicalModel.ft

theorem nonempty_radicalModel : Nonempty (C.RadicalModel a) := by
  obtain ⟨U, iU, hc, hf, hr⟩ := (dynamicBaseRepresentability _ C.G
    (C.torusMap (C.chartVector a))).2.1
  have ha : IsAffineHom U.X.hom := by
    rw [← Over.w iU.hom.hom]
    infer_instance
  exact ⟨⟨U, iU, hr⟩⟩

namespace RadicalModel
variable {C a} (W : C.RadicalModel a)

theorem centralizer : (Dynamic.centralizer (C.torusMap (C.chartVector a))).IsRepresentedBy C.i :=
  (C.centralizer_iff _).mpr (C.chart_zeros a)

/-- Character of the common Levi on the top exterior power of the radical Lie algebra. -/
def det : rationalCharacters C.M :=
  (Dynamic.centralizerAdjointAction (centralizer (C := C) (a := a)) W.rep).determinantCharacter
    (Lie.finiteCoordinates W.U)

/-- On another chart's radical the height evaluated at the determinant is nonpositive. -/
theorem height_nonpos (hc : C.Integral) (b : Fin (C.parabolics.n + 1))
    {n : rationalPoints C.G} (hn : n ∈ C.radical (C.chartVector b)) :
    (C.parabolics.chart a).height n W.det ≤ 0 := by
  let P := C.parabolics.chart a
  have hp : (Dynamic.parabolic (C.torusMap (C.chartVector a))).IsRepresentedBy P.p :=
    ⟨P.parabolic.isClosedSubgroup.mono_overHom, C.chart_range a⟩
  let : IsAffineHom P.P.X.hom := P.parabolic.isClosedSubgroup.isAffineHom
  let : IsAffine P.P.X.left := isAffine_of_isAffineHom P.P.X.hom
  let τ := CommGroupScheme.groupHom (C.chartVector b) ≫ C.P.inclusion ≫ P.l
  have hτ : τ ≫ P.p = C.torusMap (C.chartVector b) := by
    unfold τ
    rw [Category.assoc, Category.assoc, P.inclusion]
    rfl
  obtain ⟨m, u, hu, k, hk, rfl⟩ := C.chart_factor a n
  let z := rationalPoints.map C.i m
  have hz : z ∈ (Dynamic.parabolic (C.torusMap (C.chartVector a))).rationalPoints := by
    apply Dynamic.centralizer_le_parabolic
    rw [← (centralizer (C := C) (a := a)).2]
    exact ⟨m, rfl⟩
  have hu' : z * u * z⁻¹ ∈ C.radical (C.chartVector a) :=
    Dynamic.conj_mem_unipotent _ hz hu
  have ha : LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval W.det m : F) ≤ 1 :=
    Dynamic.iwasawaDeterminantSign hp (centralizer (C := C) (a := a)) W.rep
      (Lie.finiteCoordinates W.U) τ hτ C.B.integralPoints (C.adjoint_position hc _) _ hn
      _ hu' m k hk (by change z * u * k = z * u * z⁻¹ * z * k; rw [inv_mul_cancel_right])
  rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hk, LocalParabolic.height_mul,
    C.height_radical a hu, add_zero]
  have hl : 0 < Real.log (LocalField.residueCardinality F : ℝ) :=
    Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  apply nonpos_of_mul_nonpos_right _ hl
  rw [← ((localHeightWeight.{0,0,0,u} C.M).1 m W.det).2, ← Real.exp_le_one_iff, exp_localHeight]
  exact ha

local notation "K" => SeparableClosure F
local notation "b" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange b
local notation "T" => Functor.obj (CommGroupScheme.baseChange b) C.P.torus

/-- The restricted character is the sum of geometric positive weights with multiplicities. -/
theorem restrict_det :
    C.L.weight (LeviHeight.restrict C.P C.L W.det) =
      ∑ᶠ (α : characterLattice T) (_ : 0 < latticePairing T α
        (cocharacterLattice.baseChange b C.P.torus (C.chartVector a))),
        (Module.finrank K (weightSpace ((B).map (C.P.inclusion ≫ C.i)) α) : ℤ) • α := by
  let : IsAffineHom ((B).obj W.U).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd W.U.X.hom b)
    infer_instance
  let : LocallyOfFiniteType ((B).obj W.U).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd W.U.X.hom b)
    infer_instance
  let : IsAffineHom ((B).obj C.G).X.hom := C.Q.isConnectedReductive.isAffineHom
  let : Smooth ((B).obj C.G).X.hom := C.Q.isConnectedReductive.smooth
  let : IsAffineHom ((B).obj C.M).X.hom := C.P.isConnectedReductive.isAffineHom
  let : IsAffine ((B).obj C.M).X.left := isAffine_of_isAffineHom ((B).obj C.M).X.hom
  let c := Lie.finiteCoordinates ((B).obj W.U)
  have hZ := centralizer (C := C) (a := a)
  have hx : CommGroupScheme.groupHom (cocharacterLattice.baseChange b C.P.torus (C.chartVector a)) ≫
      (B).map C.P.inclusion ≫ (B).map C.i =
      Dynamic.baseChangeCocharacter b (C.torusMap (C.chartVector a)) := by
    rw [torusMap, Dynamic.baseChangeCocharacter_comp, Functor.map_comp,
      cocharacterLattice.groupHom_baseChange_dynamic]
  have hr := Dynamic.centralizerDeterminantCharacter_restrict
    (Dynamic.isRepresentedBy_centralizer_baseChange b _ hZ)
    (Dynamic.isRepresentedBy_unipotent_baseChange b W.rep) c C.P.isSplitTorus
    ((B).map C.P.inclusion) _ hx
  change C.L.weight (C.L.weight.symm (characterLattice.baseChange b C.P.torus
    ((Dynamic.centralizerAdjointAction hZ W.rep).lieDeterminantCharacter
      (Lie.finiteCoordinates W.U) C.P.inclusion))) = _
  rw [LinearEquiv.apply_symm_apply, AutomorphicAction.lieDeterminantCharacter_baseChange F K _ _ _ c,
    adjoint_baseChange, Functor.map_comp]
  exact hr

end RadicalModel
end LocalLevi
end Langlands.Endoscopy.Weighted
