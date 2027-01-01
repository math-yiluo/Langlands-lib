import Langlands.Endoscopy.GlobalPacket.Exhaustion.MWMatching
import Langlands.Stabilization.Spectral.AdelicPairTraceProof
import Langlands.Stabilization.Global.HeckeParameterSlice

/-! # The endoscopic pair sum for one global parameter -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 7500000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.Stabilization.Spectral.Theorem
open Langlands.Stabilization
universe r u v w k

universe q
open HeckeParameterSlice HeckeRegroup

variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {U : P.ComparisonData N d}
    {W : Formula.{v,w,v,w,0,q} B d} {family : Set (Situation.{v,w,v,w,0,q} F)}
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    {Y : P.SpectralExpansion Φ N d O} {V : Finset (FinitePlace F)}

/-- Select by the class of an ambient Satake family realizing the outside
character. The summand vanishes also when there is no such family. -/
def mwShellTerm (Φ : HeckeParameter X E C n) (N : AdelicSpectralNorms T)
    (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) (V : Finset (FinitePlace F))
    (g : Tests B) (ψ : LinearParameters C n) (a : Shell N (Φ.t ψ) × K.Character V) : ℂ :=
  if ∃ p : X.U.CAAt X.D V, AdelicLevels.Realizes a.2 p.val ∧ classOf p = Φ.c ψ then
    B.pairTrace (V := V) (fun j => g j.val) a.1.val a.2
  else 0

/-- Transfer each term before summing. A nonzero sliced coefficient
forces realization of the outside character on the target. -/
theorem MWRecovery.shellTerm (h : MWRecovery U W family) (A₀ : U.Comparison)
    (slice : Result Y) (hv : X.V ⊆ V) (f : X.D.space) (g : Tests B)
    (hg : Matching B V (A₀.e f) g) (ψ : LinearParameters C n)
    (a : Shell N (Φ.t ψ) × K.Character V) :
    mwShellTerm Φ N B V g ψ a = S.trace (S.part (coeff Φ S d ψ) V a.1.val a.2) (A₀.e f) := by
  have hr := U.aligned.ramified.trans hv
  unfold mwShellTerm
  split_ifs with hel
  · obtain ⟨p, hp, he⟩ := hel
    rw [slice.labels V hv a.2 p hp a.1.val ψ, ite_eq_left he, (h.atLevel V hr).1]
    have hm : B.MatchesTest V (A₀.e f) (fun j => g j.val) := fun j => Or.inl (hg _ j.property)
    exact ((adelicPairTrace B N U.endoscopy V hr (A₀.e f)).2 _ hm a.1.val a.2).2.symm
  · have hz : S.part (coeff Φ S d ψ) V a.1.val a.2 = 0 := by
      by_contra hn
      have hd : S.part d V a.1.val a.2 ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
        exact fun e => part_support hi (congrFun e i)
      obtain ⟨p, hp⟩ := HeckeTransferred.realized U.aligned Y.inputs.identity hv hd
      let b : X.U.CAAt X.D V := ⟨p, HeckeTransferred.compatible U.aligned U.chart hd hp⟩
      have he : classOf b ≠ Φ.c ψ := fun e => hel ⟨b, hp, e⟩
      rw [slice.labels V hv a.2 b hp a.1.val ψ, ite_eq_right he] at hn
      exact hn rfl
    rw [hz]
    simp [AdelicSpectrum.trace, AdelicSpectrum.traceAt, AdelicSpectrum.infinitesimalPart]

/-- The full joint sum across the infinitesimal shell and outside
characters evaluates to the coefficient slice on the original test. -/
theorem MWRecovery.shell (h : MWRecovery U W family) {A₀ : U.Comparison}
    (hY : U.AtParameters A₀ Y) (slice : Result Y) (hv : X.V ⊆ V) (f : X.Level V)
    (g : Tests B) (hg : Matching B V (A₀.e (includeLevel f)) g) (ψ : LinearParameters C n) :
    HasSum (mwShellTerm Φ N B V g ψ) (S.trace (coeff Φ S d ψ) (A₀.e (includeLevel f))) := by
  have hs := slice.pairs V hv ψ f
  rw [← slice.value, hY.same] at hs
  exact hs.congr_fun fun a => h.shellTerm A₀ slice hv _ g hg ψ a

end Langlands.Endoscopy.GlobalPacket.Exhaustion
