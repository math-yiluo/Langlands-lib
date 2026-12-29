import Langlands.Stabilization.Geometric.OrdinaryTrace
import Langlands.Stabilization.Geometric.AuxiliaryResidualsProof
import Langlands.Stabilization.Geometric.GeometricTraceProof

/-! # Constructing the full geometric trace on an ordinary solution -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F]

private def quotientMaps (X : GeometricSetting F) (P : ProperTransfers.{0,0,0,0} X.D) : Prop :=
  ∀ e, ∃ t : X.T.space →ₗ[ℂ] ((P.aux e).tests.space ⧸ (P.aux e).basis.stablyNull),
    ∀ f g, (P.aux e).Match f g → t f = (P.aux e).basis.stablyNull.mkQ g

private theorem maps_of_realized {X : GeometricSetting F} {P : ProperTransfers.{0,0,0,0} X.D}
    (h : X.Realized P) : quotientMaps X P := by
  obtain ⟨S, Z, ζ, V, T, D, R, _, he, hp⟩ := h
  apply (congrArg (fun Y : Σ B : GeometricSetting F, ProperTransfers.{0,0,0,0} B.D =>
    quotientMaps Y.1 Y.2) hp).mpr
  intro e
  let E := R.entry e
  obtain ⟨hs, _, H, _⟩ := he e
  obtain ⟨s, hsec⟩ := E.src.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨(E.compatible.pull H).comp s, ?_⟩
  intro f g hg
  change E.Match f g at hg
  obtain ⟨a, b, rfl, hb, hgb⟩ := hg
  exact (E.compatible.pull_eq H E.good _ _ (DFunLike.congr_fun hsec (E.src a))).trans
    ((E.compatible.pull_match H hb).trans ((Submodule.Quotient.eq _).mpr hgb).symm)

namespace OrdinaryFamily.Solution.AuxiliaryTraces

variable {A : OrdinaryFamily F} {U : A.Solution} {i : ↥A.settings}
    {B : U.AuxiliaryTraces i} {I : i.val.T.space →ₗ[ℂ] ℂ}

private theorem unique_step (hm : (A.transfers i).Matches)
    {T T' : GeometricTrace (U.problem i)} (h : B.Step I T) (h' : B.Step I T') :
    T = T' := by
  have hi := h.1.trans h'.1.symm
  have ht : T.transfer = T'.transfer := by
    funext e
    apply LinearMap.ext
    intro f
    obtain ⟨g, hg⟩ := (hm e).1.1 f
    exact (T.onMatch e f g hg).trans (T'.onMatch e f g hg).symm
  have hl : T.lower = T'.lower := by
    funext e
    apply LinearMap.ext
    intro x
    obtain ⟨g, rfl⟩ := ((A.transfers i).aux e).basis.stablyNull.mkQ_surjective x
    exact (h.2 e g).trans (h'.2 e g).symm
  cases T
  cases T'
  simp only at hi ht hl
  subst_vars
  rfl

private theorem step_iff (h : A.Inputs) (hm : (A.transfers i).Matches) :
    B.Stable ↔ ∃! T, B.Step I T := by
  constructor
  · intro hs
    choose t ht using maps_of_realized (h.realized i)
    let T : GeometricTrace (U.problem i) :=
      { invariant := I
        transfer := t
        onMatch := ht
        lower := fun e => ((A.transfers i).aux e).basis.stablyNull.liftQ
          ((B e).residual ((A.transfers i).aux e).quasiSplit) (hs e) }
    have hT : B.Step I T := ⟨rfl, fun _ _ => rfl⟩
    exact ⟨T, hT, fun _ h' => unique_step hm h' hT⟩
  · rintro ⟨T, hT, _⟩ e g hg
    exact (hT.2 e g).symm.trans ((geometricTrace T).2.2.2.1 e g hg)

private theorem equations [DecidableEq (Place F)] (H : A.Inputs) (hc : A.Conclusions U.a)
    {T : GeometricTrace (U.problem i)} (hT : B.Step I T) : B.Equations I T := by
  have ht := geometricTrace T
  refine ⟨fun h => (ht.2.1 h).trans hT.1, ?_⟩
  intro f g hg
  obtain ⟨hp, hd⟩ := ht.2.2.2.2 f g hg
  constructor
  · rw [ht.1]
    change T.proper f + (if h : i.val.G.toMultipleGroup.IsQuasiSplit then T.residual h else 0) f = _
    refine congrArg₂ (· + ·) (hp.trans (finsum_congr fun e => ?_)) ?_
    · exact congrArg (fun z => (((A.transfers i).aux e).weight : ℂ) * z) (hT.2 e (g e))
    · split <;> rfl
  · intro hl hs
    have hi := (auxiliaryResiduals H U i orbital (Or.inl rfl) (fun _ => hl)).1.mp hs
    have hf := (((hc.2.2.2.2 U.b U.solves).1 i).2 orbital).1
    refine (hd hf (hc.2.1 i)).trans (finsum_congr fun e => ?_)
    rw [hT.2 e (g e), hi e (g e) Submodule.mem_top]
    rfl

end OrdinaryFamily.Solution.AuxiliaryTraces

theorem ordinaryTrace : OrdinaryTraceStatement := by
  intro F _ _ _ A H U i I B
  have hc := (ordinaryRecursion A H).2 U.a U.extracts
  exact ⟨OrdinaryFamily.Solution.AuxiliaryTraces.step_iff H (hc.2.1 i),
    fun _ hT => OrdinaryFamily.Solution.AuxiliaryTraces.equations H hc hT⟩

end Langlands.Stabilization.Geometric
