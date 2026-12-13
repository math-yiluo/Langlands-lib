import Langlands.Representation.RealReductive.BlattnerStrictness
import Langlands.Representation.RealReductive.BlattnerModelGlobalization
import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleGKInfinitesimalCharacter
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesOfSquareIntegrableCoefficientsProof
import Langlands.Representation.Archimedean.GKModuleTransport
import Mathlib.Algebra.Module.Shrink

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean HarishChandraPair
universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule
open private rank_le_aleph0_of_finitelyGenerated from
  Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleGKInfinitesimalCharacter

/-- Finite generation gives a model in every carrier universe. -/
theorem exists_equivalent_of_finitelyGenerated (X : GKModule.{u,v,w} R)
    (hf : X.IsFinitelyGenerated) : ∃ Y : GKModule.{u,v,w'} R, X.IsEquivalent Y := by
  let B := Module.Free.chooseBasis ℂ X.Space
  let ι := Module.Free.ChooseBasisIndex ℂ X.Space
  have : Countable ι := Cardinal.mk_le_aleph0_iff.mp
    (B.mk_eq_rank''.le.trans (rank_le_aleph0_of_finitelyGenerated X hf))
  have : Small.{w'} ι := Countable.toSmall ι
  have : Small.{w'} X.Space := by
    apply small_of_injective (f := fun x i => B.repr x (i : ι))
    exact fun _ _ h => B.repr.injective (Finsupp.ext (congrFun h))
  let e : X.Space ≃ₗ[ℂ] Shrink.{w'} X.Space := (Shrink.linearEquiv ℂ X.Space).symm
  let Y : GKModule.{u,v,w'} R := {
    Space := Shrink.{w'} X.Space
    compactAction := Langlands.Clifford.transportRep e X.compactAction
    lieAction := transportLie e X.lieAction
    compatible := R.harishChandraPair.isGKModule_transport X.compatible e }
  refine ⟨Y, e, fun k x => ?_, fun Z x => ?_⟩
  · change e (X.compactAction k x) = e (X.compactAction k (e.symm (e x)))
    rw [LinearEquiv.symm_apply_apply]
  · change e (X.lieAction Z x) = e (X.lieAction Z (e.symm (e x)))
    rw [LinearEquiv.symm_apply_apply]

/-- All the data of a Blattner model pass along a module equivalence. -/
theorem IsEquivalent.isBlattnerModel {X : GKModule.{u,v,w} R} {Y : GKModule.{u,v,w'} R}
    (h : X.IsEquivalent Y) {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hx : R.IsBlattnerModel 𝔱 lam X) : R.IsBlattnerModel 𝔱 lam Y := by
  obtain ⟨hi, ha, ⟨b, hb⟩, hs, hspec, χ, hχ, hz⟩ := hx
  obtain ⟨e, heK, heL⟩ := h.symm
  let f : Y.compactAction.IntertwiningMap X.compactAction := {
    toLinearMap := e.toLinearMap
    isIntertwining' := fun k => LinearMap.ext (heK k) }
  refine ⟨?_, ?_, ⟨b.comap f e.injective, ?_⟩, h.hasStrictCoinvariants hs,
    h.hasBlattnerSpectrum ht hspec, χ, hχ, ?_⟩
  · obtain ⟨d, hK, hL⟩ := h
    exact isIrreducibleGKModule_of_linearEquiv d hK hL hi
  · obtain ⟨d, hK, _⟩ := h
    exact isAdmissibleGKModule_of_linearEquiv d hK ha
  · intro Z hZ x y
    change b.inner (e.toLinearMap (Y.lieAction Z x)) (e.toLinearMap y) +
      b.inner (e.toLinearMap x) (e.toLinearMap (Y.lieAction Z y)) = 0
    rw [heL, heL]
    exact hb Z hZ _ _
  · intro z
    apply LinearMap.ext
    intro y
    apply e.injective
    change e.toLinearMap (envelopingAction Y.lieAction z y) = e.toLinearMap (χ z • y)
    rw [envelopingAction_intertwine Y.lieAction X.lieAction e.toLinearMap heL, hz, map_smul]
    rfl

end GKModule

/-- The three representation-theoretic inputs suffice for every carrier universe. -/
theorem integralBlattnerConstructionReduction :
    IntegralBlattnerConstructionReductionStatement.{u,v,w} := by
  intro hs hb hj 𝔸 _ _ _ _ _ G _ _ _ R hc 𝔱 ht lam hp hr hρ
  obtain ⟨X, hx⟩ := integralBlattnerConstruction_max hs hb hj 𝔸 G R hc 𝔱 ht lam hp hr hρ
  obtain ⟨Y, he⟩ := GKModule.exists_equivalent_of_finitelyGenerated.{u,v,max u v,w} X
    (X.isFinitelyGenerated_of_isIrreducible hx.1)
  exact ⟨Y, he.isBlattnerModel ht hx⟩

end Langlands.RealReductive
