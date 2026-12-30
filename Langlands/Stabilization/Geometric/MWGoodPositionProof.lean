import Langlands.Stabilization.Geometric.MWGoodPosition
import Langlands.GroupScheme.IntegralModel.HyperspecialMaximalSplitTorus
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.BruhatTits.IntegralModels.Transport.Model
import Langlands.GroupScheme.HomConjugacy

/-! # Simultaneous correction of the transporters at the added places -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Global Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization

open Descent.GeometricCoefficients Descent.StableCorrespondence Langlands.Stabilization.Geometric
open Descent.GeometricCoefficients.Input

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace GoodPosition

attribute [local instance] localAffine localSchemeAffine localTopology

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {v : FinitePlace F}

local instance : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
local instance : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  FiniteCompletion.isNonarchimedeanLocalField v

variable {G : GroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v))))}
  {A : CommGroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v))))}
  {i : A.toGrp ⟶ G}

/-- Change the generic identification so that the generic torus contains `i`. -/
private theorem move (hG : IsConnectedReductive G)
    (M : LocalFieldIntegralModel (AtPlace F (.inr v)) G) (hM : IsReductive M.group)
    (hi : IsSplitSubtorus i) : ∃ g, Positioned i M.integralPoints g := by
  have := hG.isAffineHom
  have := hG.smooth
  let k := AtPlace F (.inr v)
  have hred := hM.isConnectedReductive_baseChange (Spec.algebraMap ↥𝒪[k] 𝓀[k])
  obtain ⟨S, j, hj, hc, hs, ht⟩ :=
    IntegralModel.exists_maximalSplitTorus_of_reductive_localField hG M hred
  obtain ⟨T, t, ht', a, ha⟩ := exists_maximalSplitTorus_extension G i hi
  obtain ⟨g, e, he⟩ :=
    (maximalSplitTorusConjugacy k G hG).1 _ T (M.genericTorusMap S j) t ht ht'
  -- The underlying integral group and the special fibre are unchanged.
  let N := M.transport (G.innerIso g)
  have hgen : N.genericTorusMap S j = M.genericTorusMap S j ≫ (G.innerIso g).hom := by
    unfold N
    rw [IntegralModel.genericTorusMap, IntegralModel.transport_genericIso_hom,
      IntegralModel.genericTorusMap, Category.assoc]
  refine ⟨g, N, ⟨hred, S, j, hj, hc, hs, ?_, a ≫ e.inv, ?_⟩, ?_⟩
  · rw [hgen]
    exact ht.comp_iso (G.innerIso g)
  · rw [hgen, he, Category.assoc, Iso.inv_hom_id_assoc, ha]
  · unfold N LocalFieldIntegralModel.integralPoints
    rw [IntegralModel.transport_integralPoints]
    have h : MulAut.conj g = ⇑(rationalPoints.map (G.innerIso g).hom) := by
      funext x
      rw [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self]
      rfl
    rw [h]
    rfl

private theorem moveLevel (C : Input F V) {X : Triplet F} (e : C.X = X)
    (hv : (Sum.inr v : Place F) ∉ V)
    {j : A.toGrp ⟶ localGroup X v} (hj : IsSplitSubtorus j) :
    ∃ g, Positioned j (C.levelIn X e v hv) g := by
  cases e
  obtain ⟨M, hM, -⟩ := (C.levels v hv).property
  change ∃ g, Positioned j (C.levels v hv).val.K g
  rw [hM]
  exact move (atCompletion C.X.space (.inr v)).reductive M.model M.reductive hj

private theorem openLevel (C : Input F V) {X : Triplet F} (e : C.X = X)
    (hv : (Sum.inr v : Place F) ∉ V) :
    letI := (atCompletion X.space (.inr v)).reductive.isAffineHom
    letI := isAffine_of_isAffineHom (localGroup X v).X.hom
    letI := rationalPointTopology (AtPlace F (.inr v)) (localGroup X v).X
    IsOpen (C.levelIn X e v hv : Set (rationalPoints (localGroup X v))) := by
  cases e
  exact (C.levels v hv).val.isOpen

/-- Correct an arbitrary transporter on the right, using the given changes of coordinates. -/
private theorem correct (position : HyperspecialAdjointPositionStatement.{0})
    (D : UnitPlace v G) (hi : IsSplitSubtorus i)
    {K L : Subgroup (rationalPoints G)} {g h : rationalPoints G}
    (hg : Positioned i K g) (hh : Positioned i L h)
    (m : rationalPoints D.adj) (hm : D.hp.innerAction.act m '' (K : Set _) = (L : Set _)) :
    ∃ c : rationalPoints D.adj,
      D.hp.innerAction.act c '' (K : Set _) = (K : Set _) ∧
      (∀ (Z : Over (Spec (CommRingCat.of (AtPlace F (.inr v))))) (z : Z ⟶ A.X),
        D.hp.innerAction.act (D.adj.constantPoint
          ((h ≫ D.p.hom.hom) * (m * c) * (g ≫ D.p.hom.hom)⁻¹) Z)
          (z ≫ i.hom.hom) = z ≫ i.hom.hom) ∧
      D.hp.innerAction.act (m * c) '' (K : Set _) = (L : Set _) := by
  obtain ⟨M, hM, eM⟩ := hg
  obtain ⟨N, hN, eN⟩ := hh
  let act := fun r : rationalPoints D.adj => D.hp.innerAction.act r
  let P := rationalPoints.map D.p
  have comp (r s : rationalPoints D.adj) (U : Set (rationalPoints G)) :
      act (r * s) '' U = act r '' (act s '' U) := by
    rw [Set.image_image]
    exact congrArg (fun f => f '' U) (funext (D.hp.innerAction.act_mul_left r s))
  have cancel (r : rationalPoints D.adj) (U : Set (rationalPoints G)) :
      act r⁻¹ '' (act r '' U) = U := by
    rw [Set.image_image]
    simp only [act, AutomorphicAction.act_inv_act, Set.image_id']
  have lift (r : rationalPoints G) : ⇑(MulAut.conj r) = act (P r) := by
    funext z
    exact (D.hp.innerAction_act_lift r z).symm
  rw [lift] at eM eN
  change act m '' _ = _ at hm
  -- Apply the adjoint position hypothesis in the two models.
  have hx : act (P h * m * (P g)⁻¹) '' (M.integralPoints : Set _) =
      (N.integralPoints : Set _) := by
    rw [comp, ← eM, cancel, comp, hm, eN]
  obtain ⟨y, hy, he⟩ := position _ G D.adj D.p D.hp A i hi M N hM hN _ hx
  change act y '' _ = _ at he
  -- Returning to the original coordinates gives a second transporter from K to L.
  let r := (P h)⁻¹ * y * P g
  have hr : act r '' (K : Set _) = (L : Set _) := by
    unfold r
    rw [comp, eM, comp, he, ← eN, cancel]
  refine ⟨m⁻¹ * r, ?_, ?_, ?_⟩
  · change act (m⁻¹ * r) '' _ = _
    rw [comp, hr, ← hm, cancel]
  · have hcoord : P h * (m * (m⁻¹ * r)) * (P g)⁻¹ = y := by
      unfold r
      group
    simp only [rationalPoints.map_apply, P] at hcoord
    rw [hcoord]
    exact hy
  · rw [mul_inv_cancel_left]
    exact hr

private theorem units (unit : HyperspecialUnitStatement.{0,0})
    (haar : HarmonicAnalysis.AdjointInnerHaarStatement.{0}) (U : Units v)
    (h : U.Carries) (ho : U.OpenTarget) : ∀ z, U.second (U.act z) = U.first z := by
  have := U.D.hp.isConnectedReductive.isAffineHom
  have := isAffine_of_isAffineHom U.G.X.hom
  let := rationalPointTopology (AtPlace F (.inr v)) U.G.X
  let := U.D.measurable
  let := U.D.borel
  let := U.D.haar
  exact (unit haar _ U.G U.D.adj U.D.p U.D.hp U.D.dg U.K U.K' U.m ho h).2.1

end GoodPosition

open GoodPosition in
/-- Position both levels at each added place. For every such pair of choices, obtain the
right correction and the pullback of the normalized ambient unit. -/
theorem mwGoodPosition : MWGoodPositionStatement := by
  intro position unit haar F _ _ V W B C e D A i hi K K'
  constructor
  · have h₁ : ∀ v, ∃ g, Positioned (i v) (K v) g :=
      fun v => moveLevel B rfl (outside v) (hi v)
    have h₂ : ∀ v, ∃ h, Positioned (i v) (K' v) h :=
      fun v => moveLevel C e.symm (outside v) (hi v)
    choose g hg using h₁
    choose h hh using h₂
    exact ⟨g, h, fun v => ⟨hg v, hh v⟩⟩
  · intro g h hpos m hm
    choose c hc ht using fun v =>
      correct position (D v) (hi v) (hpos v).1 (hpos v).2 (m v) (hm v)
    refine ⟨c, hc, fun v => ⟨(ht v).1, (ht v).2, ?_⟩⟩
    exact units unit haar (ambientUnits B C e D m c v) (ht v).2
      (openLevel C e.symm (outside v))

end Langlands.Stabilization
