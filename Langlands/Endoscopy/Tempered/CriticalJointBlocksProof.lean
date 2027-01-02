import Langlands.Endoscopy.Tempered.CriticalJointBlocksStatement
import Langlands.Endoscopy.Tempered.CriticalWeilProof
import Langlands.Endoscopy.Tempered.CriticalSatakeProof

/-! # The block of a nonempty selected joint label -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4800000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical NumberField InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicWeilRestriction
open Langlands.GroupScheme Langlands.Analysis
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Spectral
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.Unramified Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum
open private Coordinates.surj Coordinates.polynomial from Langlands.Endoscopy.Tempered.CriticalCoordinatesProof
open private string_polynomial from Langlands.Endoscopy.Tempered.CriticalSatakeProof

universe B α β
attribute [local instance] discreteHeckeGeneralLinearIsAffine
  discreteHeckeGeneralLinearLocallyOfFiniteType

theorem criticalJointBlocks : CriticalJointBlocksStatement.{B,α,β} := by
  intro hg F K _ _ _ _ _ _ C N X _ _ A _ _ _ _ _ κ H Φ χ hdata hl V J
  suffices hd : H.DiscreteBlocks Φ J from ⟨hd, fun hsep φ hn =>
    ⟨H.empty_of_nonsimple Φ J hsep hd φ hn.ne', H.main_sum_zero Φ J hsep hd φ hn.ne'⟩⟩
  cases N with
  | zero => exact (Nat.lt_irrefl _ Φ.positive).elim
  | succ r =>
    obtain ⟨e, hξ, hs⟩ := hdata r rfl
    let L := AdelicLevels.ofOutside X.U.K X.U.compact J.K J.level
    have hfac := (criticalWeil H Φ.std χ e ⟨L, rfl⟩ hξ hs).1
    obtain ⟨T, hT⟩ := canonicalWeilIsometry H.inductionData.hG
      (isConnectedReductive_generalLinear K (Fin (r + 1))) e
    have hcompact : IsCompact (outside (G := X.G) X.U.K V : Set (AdelicGroupPoints F X.G)) := by
      rw [← J.level]
      exact J.K.isCompact.image continuous_subtype_val
    have htriv : ∀ k ∈ outside (G := X.G) X.U.K V, H.B.ξ k = 1 :=
      fun k hk => H.B.normOne k (compactSubgroup_le_normOneSubgroup F X.G _ hcompact hk)
    rintro a ⟨_, W, hw, _⟩
    obtain ⟨y, hy, hy0, hyK, -⟩ := hw.2.1
    let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
    let R := canonicalL2RightAction K G centralSplitTorusCharacter
      (isConnectedReductive_generalLinear K (Fin (r + 1)))
    let P := W.map T.toLinearEquiv.toLinearMap
    have hW := (isIrreducibleSubrepresentation_characterTwist_iff _ H.B.ξ W).mp hw.1
    let E := (ambientEquiv F K e).toMulEquiv
    have hP : IsIrreducibleSubrepresentation R P :=
      Coordinates.surj E R P (IsIrreducibleSubrepresentation.map_linearIsometryEquiv
        (σ := R.comp E.toMonoidHom) T hT hW)
    obtain ⟨m, d, S, Q, hm, hdeg, hS, hstring⟩ := criticalString hg K r P hP
    have hdegree : (d + 1) * m = r + 1 := (Nat.mul_comm _ _).trans hdeg
    obtain ⟨l, hl⟩ := hl d ⟨m, hdegree.symm⟩ S Q hS
    refine ⟨⟨d.succPNat, l, ⟨m, hm⟩⟩, hdegree, ?_⟩
    have hfin := eventually_cofinite.mp hl
    filter_upwards [hfac, SpectralSystem.eventually_avoidsAbove (F := F) Q.exceptional,
      SpectralSystem.eventually_avoidsAbove (F := F) hfin.toFinset] with p hlocal hQ hgood hp w
    have hlabel := hgood w
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hlabel
    obtain ⟨hlu, hpol⟩ := hlabel (hQ w)
    refine ⟨hlu, fun x hx => ?_⟩
    obtain ⟨t, χloc, ht, hχloc, hscalar⟩ := hstring w.val (hQ w)
    obtain ⟨inc, hi, hC, hsplit, hdiag, hlift⟩ := hlocal (fun h => hp ((J.family a).val.good h)) w
    obtain ⟨u, hpoly, hu⟩ := hlift x
    rw [hx] at hu
    let ins := ofPlace F X.G (.inr p)
    let ψ := H.B.ξ.comp ins
    let f := fun k => T (H.B.action (ins k) y)
    let σ := canonicalL2LocalAction K r w.val
    have hψ : ∀ k ∈ (X.U.K p).toSubgroup, ψ k = 1 :=
      fun k hk => htriv _ (X.U.ofPlace_mem_outside hp hk)
    have hf (g) : f (inc g) = (ψ (inc g) : ℂ) • σ g (T y) := by
      dsimp only [f, ins, NormalizedDiscrete.Datum.action]
      have hi' : ambientEquiv F K e (ofPlace F X.G (.inr p) (inc g)) = _ := hi g
      rw [characterTwist_apply, map_smul, hT, hi']
      rfl
    have hfixed : ∀ k ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField w.val) r,
        σ k (T y) = T y := by
      intro k hk
      have he := hf k
      rw [hψ _ ((hC _).mpr hk), Circle.coe_one, one_smul] at he
      exact he.symm.trans (congrArg T (hyK _ (X.U.ofPlace_mem_outside hp ((hC _).mpr hk))))
    have hinj : Function.Injective ins := by
      intro b c h
      simpa only [ins, atPlace_ofPlace_same] using congrArg (atPlace F X.G (.inr p)) h
    let z := (J.family a).val.value p hp
    have he (g s) (hs : IsDoubleCosetTransversal (X.U.K p).toSubgroup g s) :
        ∑ k ∈ s, f k = X.U.eval p z g • T y := by
      dsimp only [z]
      rw [← J.satake a p hp g, atOnePlace_eq_ofPlace]
      have h := congrArg T (hw.2.2.2 _ (ofPlace_mem_away hp g) _
        (X.U.transversal_ofPlace hp hs) y hy hyK)
      rw [Finset.sum_image hinj.injOn, map_sum, map_smul] at h
      exact h
    refine hpoly.trans ((Coordinates.polynomial w.val (X.U.K p).toSubgroup inc hC hsplit ψ hψ
      (χ.finiteUniformizerValue w.val) hdiag σ P (T y) ⟨y, hy, rfl⟩
      (fun h => hy0 (T.injective (h.trans T.map_zero.symm))) hfixed f hf (X.U.eval p z) he t u χloc
      hχloc hscalar hu).trans ?_)
    rw [ht]
    exact string_polynomial Φ w.val (χ.finiteUniformizerValue w.val) l m hm _ hpol

end Langlands.Endoscopy.Tempered
