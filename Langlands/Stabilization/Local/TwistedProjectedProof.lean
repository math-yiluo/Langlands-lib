import Langlands.Stabilization.Local.TwistedProjected
import Langlands.Stabilization.Local.TwistedPerturbationProof
import Langlands.Stabilization.Local.StableSupportProof

/-! # Projection of the compact representatives for singular inputs -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y Z : StableSpace F}

private abbrev Pair (Y : StableSpace F) :=
  {p : stableGeom Y × Set (rationalPoints Y.H) // StableSupport Y p.1 p.2}

set_option maxHeartbeats 800000 in
private theorem upper_support (R : UpperRecursion.{w} Y) :
    SupportedOnCompact (Conjugators (rationalTwist Y.θ)) (fun d : Pair Y => d.val.2)
      (fun d f => R.base d.val.1 f) := by
  intro f
  obtain ⟨K, hK, hb⟩ := (twistedPerturbation.{w} (M := R.U.space)).2
    (fun n => (R.W n).space)
    (fun n => ⟨(R.incl n).W.up, R.measures n⟩) R.I R.points R.system R.cI R.recursion ⊤ f
  obtain ⟨Ω, hΩ, hsub⟩ := exists_compact_superset (hK.image Y.E.continuous_project)
  refine ⟨Ω, hΩ, fun d hd => ?_⟩
  obtain ⟨u, P, hu, hp, he⟩ := R.lift _ _ d.property
  change R.base d.val.1 f = 0
  rw [he]
  apply hb u P hu
  refine Set.disjoint_left.mpr ?_
  rintro p h ⟨x, y, hy, eq⟩
  apply closure_avoids_conjugate hsub hd (hp ⟨p, h, rfl⟩)
    (Y.E.project (MulOpposite.unop x)) (Y.E.project y) ⟨y, hy, rfl⟩
  change p = (rationalTwist Y.φ).conj (MulOpposite.unop x) y at eq
  exact (congrArg Y.E.project eq).trans (Y.E.project_conj (MulOpposite.unop x) y)

private theorem at_target (B : ProjectedSystem.{w} Y) (i : B.Node) (h : B.target i = Z) :
    SupportedOnCompact (Conjugators (rationalTwist Y.θ)) (fun d : Pair Y => d.val.2)
      (fun d f => B.atTarget i h d.val.1 f) := by
  subst Z
  exact (StableSystem.stableSupport B.S (Conjugators (rationalTwist Y.θ))
    (fun d : Pair Y => d.val.2) (fun d j => (B.R j).base d.val.1)
    (fun j => upper_support (B.R j)) i).2

set_option maxHeartbeats 800000 in
theorem twistedProjected : TwistedProjectedStatement.{w} := by
  intro F _ _ _ _ _
  constructor
  · intro Y B i
    have h := StableSystem.stableSupport B.S (Conjugators (rationalTwist Y.θ))
      (fun d : Pair Y => d.val.2) (fun d j => (B.R j).base d.val.1)
      (fun j => upper_support (B.R j)) i
    constructor
    · intro f
      obtain ⟨Ω, hΩ, hv⟩ := h.1 f
      exact ⟨Ω, hΩ, fun d O hd => hv ⟨(d, O), hd⟩⟩
    · intro f
      obtain ⟨Ω, hΩ, hv⟩ := h.2 f
      exact ⟨Ω, hΩ, fun d O hd => hv ⟨(d, O), hd⟩⟩
  · intro X M e A R h j f
    obtain ⟨B, i, hi, he⟩ := h j
    obtain ⟨Ω, hΩ, hv⟩ := at_target B i hi f
    refine ⟨Ω, hΩ, fun d O hd ho => ?_⟩
    rw [he]
    exact hv ⟨(d, O), hd⟩ ho

end Langlands.Stabilization.Local.Twisted
