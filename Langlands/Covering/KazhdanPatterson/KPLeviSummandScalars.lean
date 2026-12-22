import Langlands.Covering.KazhdanPatterson.KPLeviTwistedScalars
import Langlands.Covering.KazhdanPatterson.KPLeviSingletonBlocks

/-! # Simultaneous block scalars of an adelic Levi summand -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 60000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open GeneralLinear Langlands.Analysis Langlands.UnitaryOccurrence Filter
open Global KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An abelian factor generating with its centralizer acts by scalars. -/
theorem IsCentralizerFactor.scalar_of_commute {M G : Type} [Group M] [Group G]
    [CompleteSpace E] [Nontrivial E] {ρ : Representation ℂ M E} {j : G →* M}
    (hj : IsCentralizerFactor j) (hc : ∀ g h, Commute (j g) (j h))
    (hn : ∀ m x, ‖ρ m x‖ = ‖x‖) (hi : IsIrreducibleAction ρ) (g : G) :
    ∃ a : ℂ, boundedAction ρ hn (j g) = a • ContinuousLinearMap.id ℂ E := by
  let π := boundedAction ρ hn
  exact Langlands.Archimedean.exists_eq_scalar_of_unitary_commute π
    (fun m => inner_map_map_of_norm hn m) ⟨inferInstance,hi⟩ (π (j g)) (by
      intro m
      obtain ⟨a,ha,b,rfl⟩ := hj m
      exact ((ha g).symm.mul_right (hc g b)).map π)

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
  (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)

/-- Scalar action on the adelic determinant-power subgroup suffices at each
place because the one-place inclusion preserves determinant powers. -/
theorem scalarTwistedPower_of_scalar (π : C.datum.cocycle.Extension →* (E →L[ℂ] E))
    (h : ∀ g : C.idelePower, ∃ a : ℂ, π g.val = a • ContinuousLinearMap.id ℂ E) :
    C.HasScalarTwistedPower v π hv := by
  intro g
  obtain ⟨a,ha⟩ := h ⟨_,C.twistedEmbedding_mem_idelePower v g.val g.property⟩
  refine ⟨a,fun x _ y _ => ?_⟩
  change ⟪y,π (C.twistedEmbedding v g.val) x⟫_ℂ = _
  rw [ha,smul_apply,ContinuousLinearMap.id_apply,inner_smul_right]

variable {l : Fin k → ℕ} (hs : ∑ i, (l i + 1) = r+1)
  (X : ∀ i, KPTraceCoverData hζ (l i + 1) c)
local notation "L" => kpLeviShape l hs
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "κ" => (fun i : Fin k => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 (X i).hc (X i).ρ)
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

/-- Simultaneous twisted scalar tests in the lower-rank adelic covers. -/
def HasBlockScalars (π : coveredLevi P L →* (E →L[ℂ] E)) : Prop :=
  ∀ i, (X i).HasScalarTwistedPower v (π.comp (C.fullBlockInclusion L X i)) hv

/-- On determinant powers any local block comparison agrees with the
adelic inclusion. Hence the simultaneous tests apply in the local Levi. -/
theorem HasBlockScalars.localize {π : coveredLevi P L →* (E →L[ℂ] E)}
    (h : C.HasBlockScalars v hv hs X π)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle L κ Hv c) σ (MonoidHom.id _)
      ((L).leviEmbedding Fv)) :
    HasScalarPowerBlocks m (π.comp (C.twistedLeviEmbedding v L)) (fun i => (X i).tameSplit v hv) := by
  intro i
  let U := powerFactorPreimage L n κ Hv c i
  let j := coveredLeviBlockInclusion L σ κ Hv c m i
  have he : (π.comp (C.twistedLeviEmbedding v L)).comp (j.comp U.subtype) =
      (π.comp (C.fullBlockInclusion L X i)).comp (((X i).twistedEmbedding v).comp U.subtype) := by
    refine MonoidHom.ext fun z => congrArg π (Subtype.ext ?_)
    exact (C.fullBlockEquiv_twistedEmbedding v hs X m i z.val z.property).symm
  exact Eq.mpr (congrArg (fun t => HasScalarFixedPairs t (((X i).tameSplit v hv).lift.range.comap U.subtype)) he) (h i)

set_option maxHeartbeats 50000 in
private theorem scalarTwistedPower_of_abelian {M G : Type} [Group M] [Group G]
    [CompleteSpace E] [Nontrivial E] (ρ : Representation ℂ M E)
    (hn : ∀ m x, ‖ρ m x‖ = ‖x‖) (hi : IsIrreducibleAction ρ)
    (f : C.datum.cocycle.Extension →* M) (j : G →* M) (e : C.idelePower →* G)
    (he : f.comp C.idelePower.subtype = j.comp e)
    (hj : IsCentralizerFactor j) (hc : ∀ g h, Commute (j g) (j h)) :
    C.HasScalarTwistedPower v ((boundedAction ρ hn).comp f) hv := by
  refine C.scalarTwistedPower_of_scalar v hv _ fun g => ?_
  obtain ⟨a,ha⟩ := hj.scalar_of_commute hc hn hi (e g)
  exact ⟨a,(congrArg (boundedAction ρ hn) (DFunLike.congr_fun he g)).trans ha⟩

section Factors
variable [CompleteSpace E] [Nontrivial E]
  (ρ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) (kpLeviShape l hs)) E)
  (hn : ∀ m x, ‖ρ m x‖ = ‖x‖) (hir : IsIrreducibleAction ρ)

include hir in
private theorem singleton_scalar (h1 : KPMezoAssumptionOne n (r+1) c) (i : Fin k) (hi : l i = 0) :
    (X i).HasScalarTwistedPower v ((boundedAction ρ hn).comp (C.fullBlockInclusion L X i)) hv :=
  scalarTwistedPower_of_abelian (X i) v hv ρ hn hir
    (C.fullBlockInclusion L X i) (C.powerBlockInclusion L i)
    (C.idelePowerBlockEquiv L X (Nat.succ_pos r) i).toMonoidHom
    (C.fullBlockInclusion_power L X i) (C.powerBlockFactor L h1 i)
    (C.powerBlockCommute_self L i (congrArg Nat.succ hi))

include hir in
/-- All individual power tests hold simultaneously outside a finite set.
Only larger blocks require the full block to act as a genuine factor. -/
theorem eventually_blockScalars_of_factors (h1 : KPMezoAssumptionOne n (r+1) c)
    (hf : ∀ i, 0 < l i → (X i).IsGenuineFactor ρ (C.fullBlockInclusion L X i)) :
    ∀ᶠ w : Global.FinitePlace K in cofinite, ∀ hw : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n,
      C.HasBlockScalars w hw hs X (boundedAction ρ hn) := by
  suffices ha : ∀ᶠ w : Global.FinitePlace K in cofinite, ∀ i,
      ∀ hw : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n,
        (X i).HasScalarTwistedPower w ((boundedAction ρ hn).comp
          (C.fullBlockInclusion L X i)) hw from ha.mono fun _ hw hv i => hw i hv
  refine eventually_all.mpr fun i => ?_
  rcases Nat.eq_zero_or_pos (l i) with hi|hi
  · exact Eventually.of_forall fun w hw => C.singleton_scalar w hw hs X ρ hn hir h1 i hi
  have hle : l i + 1 ≤ r+1 :=
    (Finset.single_le_sum (f := fun j => l j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
  have har := h1 (l i+1) (Nat.succ_lt_succ hi) hle
  exact (X i).eventually_scalarTwistedPower hn hir (hf i hi) har.1

end Factors
end KPTraceCoverData
end Langlands.KazhdanPatterson
