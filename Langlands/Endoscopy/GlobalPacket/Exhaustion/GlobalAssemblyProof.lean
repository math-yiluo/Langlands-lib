import Langlands.Endoscopy.GlobalPacket.Exhaustion.GlobalAssembly
import Langlands.TraceFormula.CanonicalTwistedIsotypicTrace

/-! # The orthogonal sum of the individual packet comparisons -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet
open Langlands.Endoscopy.Parameter.GlobalGL
open scoped Classical

universe s u a b e v p r g d w

section Assembly
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {I : Type*} {V : I → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]

private theorem sum_in {P : Submodule ℂ H} (hc : IsClosed (P : Set H))
    {x : I → H} {y : H} (hs : HasSum x y) (hx : ∀ i, x i ∈ P) : y ∈ P := by
  apply hc.mem_of_tendsto hs
  exact Filter.Eventually.of_forall fun S => P.sum_mem fun i _ => hx i

private theorem compress_mem (P : Submodule ℂ H) [CompleteSpace P]
    (T : H →L[ℂ] H) (x : P) (h : T x ∈ P) : (summandCompression P T x).val = T x :=
  congrArg Subtype.val (P.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, h⟩)

private theorem assemble [DecidableEq I] (D : Submodule ℂ H) [CompleteSpace D]
    (W : I → Submodule ℂ H) [cw : ∀ i, CompleteSpace (W i)] [cv : ∀ i, CompleteSpace (V i)]
    [ci : ∀ i, CompleteSpace ((W i).comap D.subtype)]
    (hc : IsClosed (D : Set H)) (hle : ∀ i, W i ≤ D) (hort : Pairwise fun i j => (W i).IsOrtho (W j))
    (hproj : ∀ x : D, HasSum (fun i => ((W i).comap D.subtype).starProjection x) x)
    (e : ∀ i, W i ≃ₗᵢ[ℂ] V i) :
    ∃ U : D ≃ₗᵢ[ℂ] lp V 2,
      (∀ i, Set.range (fun y : V i => U.symm (lp.single 2 i y)) =
        ((W i).comap D.subtype : Set D)) ∧
      ∀ T : H →L[ℂ] H, (∀ i, ∀ x ∈ W i, T x ∈ W i) → ∀ x : D,
        (summandCompression D T x).val = T x.val ∧
        ∀ i, U (summandCompression D T x) i =
          e i (summandCompression (W i) T ((e i).symm (U x i))) := by
  let j : ∀ i, V i →ₗᵢ[ℂ] D := fun i =>
    { toFun := fun y => ⟨((e i).symm y).val, hle i ((e i).symm y).property⟩
      map_add' := fun x y => Subtype.ext (congrArg (fun z : W i => z.val) (map_add (e i).symm x y))
      map_smul' := fun z x => Subtype.ext (congrArg (fun z : W i => z.val) (map_smul (e i).symm z x))
      norm_map' := fun x => (e i).symm.norm_map x }
  have hr (i : I) : Set.range (j i) = ((W i).comap D.subtype : Set D) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ((e i).symm y).property
    · intro hx
      exact ⟨e i ⟨x.val, hx⟩, Subtype.ext (congrArg (fun z : W i => z.val) ((e i).symm_apply_apply ⟨x.val, hx⟩))⟩
  have ho : OrthogonalFamily ℂ V j := by
    intro i k hik y z
    exact ((W k).mem_orthogonal' _).mp (hort hik ((e i).symm y).property) _
      ((e k).symm z).property
  have hh : IsHilbertSum ℂ V j := by
    apply IsHilbertSum.mk ho
    intro x _
    refine sum_in (Submodule.isClosed_topologicalClosure _) (hproj x) fun i => ?_
    apply Submodule.le_topologicalClosure
    apply le_iSup (fun i => LinearMap.range (j i).toLinearMap) i
    change _ ∈ Set.range (j i)
    rw [hr]
    exact (((W i).comap D.subtype).orthogonalProjectionOnto x).property
  let U := hh.linearIsometryEquiv
  have hs (i : I) (y : V i) : U.symm (lp.single 2 i y) = j i y :=
    hh.linearIsometryEquiv_symm_apply_single y
  refine ⟨U, fun i => ?_, ?_⟩
  · simp only [hs, hr]
  intro T ht x
  have hx : HasSum (fun i => j i (U x i)) x := by
    have h : HasSum (fun i => j i (U x i)) (U.symm (U x)) :=
      hh.hasSum_linearIsometryEquiv_symm (U x)
    rwa [U.symm_apply_apply] at h
  have hTx : T x.val ∈ D := by
    refine sum_in hc ((T.comp D.subtypeL).hasSum hx) fun i => ?_
    exact hle i (ht i _ ((e i).symm (U x i)).property)
  refine ⟨compress_mem D T x hTx, fun i => ?_⟩
  let B (k : I) (y : V k) := e k (summandCompression (W k) T ((e k).symm y))
  have hact (k : I) (y : V k) :
      U (summandCompression D T (j k y)) = lp.single 2 k (B k y) := by
    apply U.symm.injective
    rw [U.symm_apply_apply, hs]
    apply Subtype.ext
    have hty := ht k _ ((e k).symm y).property
    rw [compress_mem D T (j k y) (hle k hty)]
    change _ = ((e k).symm (e k _)).val
    rw [LinearIsometryEquiv.symm_apply_apply, compress_mem _ _ _ hty]
    rfl
  let A := (lp.evalCLM ℂ V 2 i).comp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (summandCompression D T))
  have hA (k : I) : A (j k (U x k)) = lp.single 2 k (B k (U x k)) i :=
    congrArg (fun z : lp V 2 => z i) (hact k (U x k))
  have heq : A x = A (j i (U x i)) := by
    refine (A.hasSum hx).unique (hasSum_single i ?_)
    intro k hk
    exact (hA k).trans (lp.single_apply_ne _ _ _ (Ne.symm hk))
  exact heq.trans ((hA i).trans (lp.single_apply_self _ _ _))

end Assembly

theorem globalAssembly : GlobalAssemblyStatement.{s,u,a,b,e,v,p,r,g,d,w} := by
  intro hpacket hm he hs hhecke hproj hpartition hlevels hdiscrete hradius hjoint hord hsplit
    hexhaust hmult F _ _ K _ _ _ U N G hinj hex hnorm hchars hfull n smooth counted
    A _ _ _ _ _ _ κ H _ _ hOrd I R E B Y' O J V k ha hmatch
  have hd := (hexhaust G hinj).1 hex ((hpartition G.X G.D hnorm hchars hfull).2 G.T.transfer.val)
  have fibres (ψ : LinearParameters U N) :
      (∀ f : G.X.D.symmetric G.σ, HasSum (fun i => operatorTrace (((O ψ).rep i).act f))
        (operatorTrace (G.D.operator G.T.transfer.val (G.P.t ψ) (G.P.c ψ)
          ⟨f.val, f.property.1⟩))) ∧
      ∃ e : G.summand ψ ≃ₗᵢ[ℂ] (O ψ).space, ∀ (f : G.X.D.symmetric G.σ) x i,
        e (G.D.operator G.T.transfer.val (G.P.t ψ) (G.P.c ψ) ⟨f.val, f.property.1⟩ x) i =
          ((O ψ).rep i).act f (e x i) := by
    obtain ⟨hAt, hExp, hClass, hn, hmul, hstar, W, hW, hw⟩ := hmatch ψ
    exact hpacket hm he hs hhecke hproj hpartition hlevels hdiscrete hradius hjoint hord hsplit
      G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ) hnorm hchars hfull counted H hOrd (I (G.P.t ψ))
      (R (G.P.t ψ)) (G.invariant (G.P.t ψ)) B (Y' (G.P.t ψ)) hAt hExp hClass
      (O ψ).P (O ψ).U (O ψ).loc (O ψ).ε (O ψ).C G.σ (O ψ).π V k ha hn hmul hstar W hW hw
  refine ⟨hd, ?_, ?_⟩
  · intro ψ f a tr
    exact ⟨(fibres ψ).1 f, ((hmult G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ)).2.1 a
      (G.D.operator_traceClass counted G.T.transfer.val (G.P.t ψ) (G.P.c ψ) a)).2⟩
  choose e heq using fun ψ => (fibres ψ).2
  have hle (ψ : LinearParameters U N) : G.summand ψ ≤ G.discrete := by
    rw [← hd.span]
    exact (le_iSup G.summand ψ).trans (Submodule.le_topologicalClosure _)
  have cw : ∀ i, CompleteSpace (G.summand i) := fun _ =>
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨Ue, hr, hact⟩ := assemble (V := fun i => (O i).space) G.discrete G.summand
    (cw := cw) (ci := G.completeInside) (cv := fun _ => inferInstance)
    (Submodule.isClosed_topologicalClosure _) hle hd.orthogonal hd.projections e
  refine ⟨Ue, hr, ?_⟩
  intro f x T
  have hT (ψ : LinearParameters U N) : ∀ y ∈ G.summand ψ, T y ∈ G.summand ψ := by
    intro y hy
    exact canonicalIntegratedAction_mem_of_invariant F G.X.G G.D.reductive
      (Submodule.isClosed_topologicalClosure _) (hd.invariant ψ) f.val
      (G.D.test ⟨f.val, f.property.1⟩) hy
  obtain ⟨hx, hψ⟩ := hact T hT x
  refine ⟨hx, fun ψ i => ?_⟩
  rw [hψ ψ]
  have h := heq ψ f ((e ψ).symm (Ue x ψ)) i
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h

end Langlands.Endoscopy.GlobalPacket.Exhaustion
