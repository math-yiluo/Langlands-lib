import Langlands.Endoscopy.CoTempered.MixedSupport
import Langlands.Endoscopy.CoTempered.MixedTransport
import Langlands.Endoscopy.CoTempered.MixedExistence

/-! # Signed descent on a prescribed mixed GL extension -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Sequence
open CoTempered CoTempered.MixedTransition BaseChange Langlands.Classification.SpehPair
universe u v t a b c
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n : ℕ}
    {X Y Z : GLComplex.{u,v} D n} {F : Type t} [Field F] [Algebra F E.Carrier]
    {U : Type a} [AddCommGroup U] [Module ℂ U] {δ : Representation ℂ (GeneralLinear n E.Carrier) U}
    {V : Type b} [AddCommGroup V] [Module ℂ V] {I : Representation ℂ (GeneralLinear n E.Carrier) V}
    {W : Type c} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GeneralLinear n E.Carrier) W}
    {m : ℕ} {pX : letI := D.topology; (X.traceDiagram.ρ m).IntertwiningMap δ}
    {pY : letI := D.topology; (Y.traceDiagram.ρ m).IntertwiningMap I}
    {pZ : letI := D.topology; (Z.traceDiagram.ρ m).IntertwiningMap π}

/-- Use the signed action of the middle resolution on a specified nonsplit
extension. Its maps can differ from the ones induced on the three resolutions. -/
def signedAt (s : Sequence X Y Z) (e : Extension δ I π)
    (θ : GeneralLinear n E.Carrier ≃* GeneralLinear n E.Carrier)
    (hp : letI := D.topology; Y.θ.toMulEquiv = θ)
    (hx : letI := D.topology; X.traceDiagram.Resolves m pX)
    (hy : letI := D.topology; Y.traceDiagram.Resolves m pY)
    (hz : letI := D.topology; Z.traceDiagram.Resolves m pZ)
    (hδ : δ.IsIrreducible) (hπ : π.IsIrreducible) (hU : ScalarEnd δ) (hW : ScalarEnd π)
    (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W)
    (hS : ∀ g u, S (δ g u) = δ (θ g) (S u))
    (hA : ∀ g w, A (π g w) = π (θ g) (A w)) (r β : ℂ)
    (ex : letI := D.topology; X.traceDiagram.Detects m pX S.toLinearMap r)
    (ez : letI := D.topology; Z.traceDiagram.Detects m pZ A.toLinearMap β) :
    MixedOperators.Signed e θ r β S A := by
  letI := D.topology
  have eqY (g) : Y.θ g = θ g := DFunLike.congr_fun hp g
  have eqX (g) : X.θ g = θ g := by rw [s.left, eqY]
  have eqZ (g) : Z.θ g = θ g := by rw [← s.right, eqY]
  let j := (X.chainMap Y s.i).induced hx hy
  let q := (Y.chainMap Z s.q).induced hy hz
  refine e.signedOfMaps hδ hπ hU hW j q (s.exact.induced hx hy hz) θ r β S A hy.signedOp
    (hy.twists θ (fun g x => by rw [← eqY]; exact Y.equivariant m g x)) hS ?_ ?_
  · have hsub := hx.signedOp_eq_of_detects hδ θ
      (fun g x => by rw [← eqX]; exact X.equivariant m g x) S hS r ex
    intro x
    rw [hx.natural hy (X.degreeMap Y s.i m).toLinearMap j
      (fun v => ((X.chainMap Y s.i).induced_apply hx hy v).symm)
      (X.degreeMap_op Y s.i s.left s.sub m), hsub, LinearMap.smul_apply, map_smul]
    rfl
  · have hquot := hz.signedOp_eq_of_detects hπ θ
      (fun g x => by rw [← eqZ]; exact Z.equivariant m g x) A hA β ez
    intro y
    rw [← hy.natural hz (Y.degreeMap Z s.q m).toLinearMap q
      (fun v => ((Y.chainMap Z s.q).induced_apply hy hz v).symm)
      (Y.degreeMap_op Z s.q s.right s.quot m), hquot, LinearMap.smul_apply]
    rfl

private theorem scalar_end (W : letI := D.topology;
    SmoothRep.{0,u,c} ℂ (GeneralLinear n E.Carrier)) : letI := D.topology
    W.representation.IsIrreducible → ScalarEnd W.representation := by
  let := D.topology
  intro hW f
  have ha := glFiniteLengthAdmissibility E D n W (SmoothRep.hasFiniteLength_of_isIrreducible hW)
  exact (admissibleSchur_scalarEndomorphism W.representation ha hW f).exists

/-- The standard quotient and two endpoint comparisons give the signed
operator on any specified nonsplit extension whose middle representation
is isomorphic to the terminal object. Only an ordinary intertwining
isomorphism is used. -/
theorem signedOn (s : Sequence X Y Z) (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    {M : D.Multisegment.{max u v,u}} (hn : 0 < n) (hY : IsStandardQuotient M Y.A) :
    letI := D.topology
    Y.θ.toMulEquiv = glTwist σ n hσ →
    X.A.representation.IsIrreducible → Z.A.representation.IsIrreducible →
    ∀ (U : SmoothRep.{0,u,a} ℂ (GeneralLinear n E.Carrier))
      (V : SmoothRep.{0,u,b} ℂ (GeneralLinear n E.Carrier))
      (W : SmoothRep.{0,u,c} ℂ (GeneralLinear n E.Carrier)),
      U.representation.IsIrreducible → W.representation.IsIrreducible →
    ∀ e : Extension U.representation V.representation W.representation,
      (Y.last (supportDegree M)).val.representation.Equiv V.representation →
    ∀ (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W),
      (∀ g u, S (U.representation g u) = U.representation (glTwist σ n hσ g) (S u)) →
      (∀ g w, A (W.representation g w) = W.representation (glTwist σ n hσ g) (A w)) →
    ∀ (r β : ℂ), X.TerminalComparison U.representation S r →
      Z.TerminalComparison W.representation A β →
      Nonempty (MixedOperators.Signed e (glTwist σ n hσ) r β S A) := by
  let := D.topology
  obtain ⟨B,hB,hcard⟩ := support_of_standard hn hY
  rw [supportDegree, ← hcard]
  intro hp hX hZ U V W hU hW e t S A hS hA r β ex ez
  obtain ⟨hsX,hsZ⟩ := s.supported hB
  obtain ⟨f,hx,dx⟩ := ex.resolve hsX hX hU
  obtain ⟨g,hz,dz⟩ := ez.resolve hsZ hZ hW
  have hy : Y.traceDiagram.Resolves (B.length - 1)
      (t.toIntertwiningMap.comp (Y.projection _)) := by
    obtain ⟨he,hk,hq⟩ := s.middle hx.1 hz.1
    refine ⟨he, hk.trans ?_, t.surjective.comp hq⟩
    ext v
    change Y.projection _ v = 0 ↔ t (Y.projection _ v) = 0
    rw [← map_zero t]
    exact ⟨congrArg t, fun h => t.injective h⟩
  exact ⟨s.signedAt e (glTwist σ n hσ) hp hx hy hz hU hW (scalar_end (D := D) U hU)
    (scalar_end (D := D) W hW) S A hS hA r β dx dz⟩

end Langlands.Endoscopy.TwistedAubert.GLComplex.Sequence
