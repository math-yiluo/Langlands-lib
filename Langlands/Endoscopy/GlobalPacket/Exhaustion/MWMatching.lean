import Langlands.Endoscopy.GlobalPacket.Exhaustion.MWCoefficients
import Langlands.Endoscopy.GlobalPacket.Exhaustion.MWTransfer

/-! # Class distributions and spectral traces on the same matching tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 5200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability
open Langlands.Stabilization.Spectral.Theorem

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r u v w q

variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {U : P.ComparisonData N d}
    {W : Formula.{v,w,v,w,0,q} B d} {family : Set (Situation.{v,w,v,w,0,q} F)}

/-- Uniformly in the Hecke test, every matching family on the active data
evaluates the trace at every pair and radius, the total trace, and every
invariant class distribution, including the remaining classes. -/
def MWMatching (A₀ : U.Comparison) {V : Finset (FinitePlace F)}
    {G : GeometricSide.{q} T K V} (M : MWTransfer B G) : Prop :=
  ∀ f : X.D.space, IsUnitOff K.L V (A₀.e f).val →
    (∃ g : HeckeRegroup.Tests B, HeckeRegroup.Matching B V (A₀.e f) g) ∧
    ∀ g : HeckeRegroup.Tests B, HeckeRegroup.Matching B V (A₀.e f) g →
      (∀ ν c, U.model.atHeight K V ν c (A₀.e f) 0 =
        B.pairTrace (V := V) (fun j => g j.val) ν c) ∧
      (∀ t, A₀.L t f = ∑ j ∈ B.E V, P.system.iota j * HeckeRegroup.value B j t (g j)) ∧
      S.trace d (A₀.e f) = ∑ j ∈ B.E V, P.system.iota j *
        (B.source j).spectrum.trace (B.source j).stable (g j) ∧
      ∀ O, (G.C.input G.j).invariant O (G.tests (A₀.e f)) = M.sum P.system.iota O (A₀.e f) g

theorem MWRecovery.matching (h : MWRecovery U W family) (A₀ : U.Comparison)
    {V : Finset (FinitePlace F)} (hr : ram ⊆ V) (M : MWTransfer B (W.geometry V hr))
    (hs : (W.geometry V hr).C.StableBelow (W.geometry V hr).j) : MWMatching A₀ M := by
  intro f hf
  let L := HeckeCanonical.laws.{r,u,v,w}
  have hC := h.1 (mwSituation U W) (Set.mem_insert _ _)
  have hc := (U.of_pairs heckeRealization HeckeSpectralLabels.laws hC.2.1).2.2.1
  have hw : ∀ j, P.system.iota j = B.weight j := fun j => (hc.2 j).2.2.2.2
  obtain ⟨hpair, _, hclass⟩ := h.atLevel V hr
  obtain ⟨htotal, hsource⟩ := ((L.trace.decompose B N U.endoscopy).2.2.1 V hr).2 (A₀.e f) hf
  constructor
  · have chooseTest (j : B.J) : ∃ g, j ∈ B.E V → (B.source j).tests.IsMatch V (A₀.e f) g := by
      by_cases hj : j ∈ B.E V
      · obtain ⟨g, hg⟩ := (hsource j hj).1
        exact ⟨g, fun _ => hg⟩
      · obtain ⟨_, g, _⟩ := (L.transfer (B.source j).tests (B.source j).norms
          (B.source j).stable (U.endoscopy.each j).induction (A₀.e f)).1.exists
        exact ⟨g, fun hmem => absurd hmem hj⟩
    choose g hg using chooseTest
    exact ⟨g, hg⟩
  intro g hg
  have hm : B.MatchesTest V (A₀.e f) (fun j => g j.val) := fun j => Or.inl (hg _ j.property)
  refine ⟨(((A₀.evaluation f).comparison V hr hf).2 _ hm).1, ?_, ?_, ?_⟩
  · intro t
    let R := L.trace
    have hp := ((R.size R.regroup R.regroup R.unit R.unit R.finite R.finite R.level
      R.transfer R.decompose B N U.endoscopy U.norms V hr (A₀.e f) hf g hg t).2.2
      d U.realizes.1).1 hpair
    rw [A₀.radius t f, hp]
    exact Finset.sum_congr rfl fun j _ => by rw [hw j]
  · have ht : S.trace d = B.distribution := hC.1
    rw [ht]
    refine htotal.tsum_eq.trans (Finset.sum_congr rfl ?_)
    intro j hj
    rw [(hsource j hj).2 (g j) (hg j hj), hw j]
  · intro O
    rw [← hclass O]
    exact M.endoscopic hs O (A₀.e f) g hg _ hw

end Langlands.Endoscopy.GlobalPacket.Exhaustion
