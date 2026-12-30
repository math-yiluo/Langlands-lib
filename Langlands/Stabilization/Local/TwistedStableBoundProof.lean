import Langlands.Stabilization.Local.TwistedStableBound
import Langlands.Stabilization.Local.TwistedPerturbationProof
import Langlands.Stabilization.Local.CompactWeightedProof
import Langlands.Stabilization.Local.StableSupportProof
import Langlands.Stabilization.Local.StableThetaProof

/-! # Passing an auxiliary support bound through the two subtractions -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm CompactSystem HarmonicAnalysis Filter
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y Z : StableSpace F}

private abbrev SupportedPair (Y : StableSpace F) :=
  {p : stableGeom Y × Set (rationalPoints Y.H) // StableSupport Y p.1 p.2}

private abbrev locus (p : SupportedPair Y) := p.val.2

set_option maxHeartbeats 800000 in
private theorem stage_support (G : AuxiliaryStage Y) (input : G.PointInput) :
    SupportedOnCompact (Conjugators (rationalTwist Y.θ)) (locus (Y := Y))
      (fun p (f : SchwartzBruhat (rationalPoints G.ambient.J)) => G.J p.val.1 f) := by
  intro f
  obtain ⟨D, _, d, r, h⟩ := input
  let L : SourceLevi (upperChart G.ambient G.ordinary G.converges) (upperChart Y D d) :=
    ⟨G.levi.W.up, r⟩
  obtain ⟨K, hK, hb⟩ := twistedPerturbation.{0}.1 L f
  obtain ⟨Ω, hΩ, hsub⟩ := exists_compact_superset (hK.image Y.E.continuous_project)
  refine ⟨Ω, hΩ, fun a ha => ?_⟩
  have hs := h _ _ a.property
  change G.J a.val.1 ∈ LinearMap.ker (Module.Dual.eval ℂ _ f)
  refine (Submodule.span_le.mpr ?_) hs
  rintro u ⟨p, hp, A, c, hc⟩
  have hd : Disjoint {p} (saturation (Conjugators (rationalTwist (upperChart Y D d).α)) K) := by
    apply Set.disjoint_singleton_left.mpr
    rintro ⟨x, y, hy, he⟩
    exact closure_avoids_conjugate hsub ha hp (Y.E.project (MulOpposite.unop x))
      (Y.E.project y) ⟨y, hy, rfl⟩
      ((congrArg Y.E.project he).trans (Y.E.project_conj (MulOpposite.unop x) y))
  let := A.approach
  exact tendsto_nhds_unique (hc f) ((hb _ hd p (subset_closure (Set.mem_singleton p)) A).2.1 c)

private theorem ordinary_support (R : AuxiliaryRecursion Y) (h : ∀ i, (R.group i).PointInput)
    (n : R.N) :
    SupportedOnCompact (Conjugators (rationalTwist Y.θ)) (locus (Y := Y))
      (fun p f => R.cI n p.val.1 f) :=
  CompactSystem.support R.system _ locus (fun p i => (R.group i).J p.val.1)
    (fun p i => R.cI i p.val.1) (fun p => R.recursion p.val.1)
    (fun i => stage_support (R.group i) (h i)) n

private theorem subtract_eval {I : Type} {A B : I → Tests.{0,0}}
    {W : Type} [Group W] [TopologicalSpace W] (S : StableSystem.{0,0,0,0,0} A B W)
    {D : Type} [AddCommGroup D] [Module ℂ D] (R : ∀ i, D →ₗ[ℂ] Dist (A i)) (d : D)
    (g : I) (x : (A g).Q) :
    S.subtract (fun i => (R i).flip) g x d = S.subtract (fun i => R i d) g x := by
  induction g using (measure S.dim).wf.induction with
  | h g ih =>
    rw [S.subtract_apply, S.subtract_apply]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.flip_apply]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrArg (S.coeff g s • ·) (ih _ (S.smaller g s)
      (S.lift _ (S.transfer g s x)))

private theorem row_eval (B : AuxiliaryTree Y) (d : stableGeom Y) (g : B.Node) :
    B.row g d = B.stable.stable (fun i => (B.recursions i).cI ⊤ d) g := by
  apply LinearMap.ext
  intro y
  exact subtract_eval B.stable (fun i => (B.recursions i).cI ⊤) d g (B.stable.lift g y)

private theorem row_support (B : AuxiliaryTree Y) (g : B.Node) (h : B.target g = Z)
    (input : ∀ i n, ((B.recursions i).group n).PointInput) :
    SupportedOnCompact (Conjugators (rationalTwist Y.θ)) (locus (Y := Y))
      (fun p f => B.atTarget g h p.val.1 f) := by
  subst Z
  have ht := StableSystem.stableSupport B.stable (Conjugators (rationalTwist Y.θ))
    (locus (Y := Y)) (fun p i => (B.recursions i).cI ⊤ p.val.1)
    (fun i => ordinary_support (B.recursions i) (input i) ⊤) g
  change SupportedOnCompact _ locus (fun p f => B.row g p.val.1 f)
  simp only [row_eval]
  exact ht.2

set_option maxHeartbeats 800000 in
theorem twistedStableBound : TwistedStableBoundStatement := by
  intro F _ _ _ _ _
  constructor
  · intro Y B d base
    refine ⟨row_eval B d, ?_⟩
    rw [B.stable.formula_iff]
    exact and_iff_left (funext (row_eval B d))
  · intro X M e A R hr j f
    obtain ⟨B, g, h, he, input⟩ := hr j
    obtain ⟨Ω, hΩ, hv⟩ := row_support B g h input f
    refine ⟨Ω, hΩ, fun d O hd ho => ?_⟩
    rw [he]
    exact hv ⟨(d, O), hd⟩ ho

end Langlands.Stabilization.Local.Twisted
