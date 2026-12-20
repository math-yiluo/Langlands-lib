import Langlands.Endoscopy.CoTempered.MixedSequence
import Langlands.Endoscopy.TwistedAubert.SignedDescent
import Langlands.Group.GL.LocalFieldTopology

/-! # Construction of the signed operator on the mixed GL extension -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
universe g₀ u₀ v₀ w₀
variable {G : Type g₀} [Group G] {U : Type u₀} [AddCommGroup U] [Module ℂ U]
  {V : Type v₀} [AddCommGroup V] [Module ℂ V] {W : Type w₀} [AddCommGroup W] [Module ℂ W]
  {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}

/-- The dual side of the comparison is an operator on the middle term, twisted by `θ`,
which restricts to `r` times `S` on the diagonal submodule and induces `β` times `A`
on the quotient. -/
structure Signed (E : MixedTransition.Extension δ I π) (θ : G ≃* G) (r β : ℂ)
    (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W) where
  signed : Module.End ℂ V
  twists : ∀ g x, signed (I g x) = I (θ g) (signed x)
  twistsSub : ∀ g x, S (δ g x) = δ (θ g) (S x)
  sub : ∀ x, signed (E.j x) = r • E.j (S x)
  quot : ∀ x, E.q (signed x) = β • A (E.q x)

end Langlands.Endoscopy.CoTempered.MixedOperators

namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Sequence
open CoTempered CoTempered.MixedTransition BaseChange MeasureTheory HarmonicAnalysis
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

/-- Descend the signed action of the middle cut complex with its Euler sign.
The two endpoint trace identities determine the actions on the submodule and quotient. -/
def signed (s : Sequence X Y Z) (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    (hp : letI := D.topology; Y.θ.toMulEquiv = glTwist σ n hσ)
    (hx : letI := D.topology; X.traceDiagram.Resolves m pX)
    (hy : letI := D.topology; Y.traceDiagram.Resolves m pY)
    (hz : letI := D.topology; Z.traceDiagram.Resolves m pZ)
    (hδ : δ.IsIrreducible) (hπ : π.IsIrreducible) (hI : ScalarEnd I)
    (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W)
    (hS : ∀ g u, S (δ g u) = δ (glTwist σ n hσ g) (S u))
    (hA : ∀ g w, A (π g w) = π (glTwist σ n hσ g) (A w)) (r β : ℂ) :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    letI := D.generalLinearTopologicalGroup n
    letI := D.generalLinearT2Space n
    letI := D.generalLinearLocallyCompactSpace n
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier n
    letI := borel (GeneralLinear n E.Carrier)
    letI : BorelSpace (GeneralLinear n E.Carrier) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure]
      (haδ : IsAdmissible δ) (haπ : IsAdmissible π),
      (∀ f, X.traceDiagram.alternating μ m f = r * twistedDistribution μ δ haδ S.toLinearMap f) →
      (∀ f, Z.traceDiagram.alternating μ m f = β * twistedDistribution μ π haπ A.toLinearMap f) →
      MixedOperators.Signed (s.extension hx hy hz hδ hπ hI) (glTwist σ n hσ) r β S A := by
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.generalLinearTopologicalGroup n
  letI := D.generalLinearT2Space n
  letI := D.generalLinearLocallyCompactSpace n
  letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier n
  letI := borel (GeneralLinear n E.Carrier)
  letI : BorelSpace (GeneralLinear n E.Carrier) := ⟨rfl⟩
  intro μ hμ haδ haπ ex ez
  have ec : Continuous (glTwist σ n hσ) := by rw [← hp]; exact Y.θ.continuous
  have ei : Function.Involutive (glTwist σ n hσ) := glTwist_involutive σ n hσ
  have eqY (g) : Y.θ g = glTwist σ n hσ g := DFunLike.congr_fun hp g
  have eqX (g) : X.θ g = glTwist σ n hσ g := by rw [s.left, eqY]
  have eqZ (g) : Z.θ g = glTwist σ n hσ g := by rw [← s.right, eqY]
  refine ⟨hy.signedOp, hy.twists _ (fun g x => by rw [← eqY]; exact Y.equivariant m g x), hS, ?_, ?_⟩
  · have hsub := hx.signedOp_eq_of_trace μ haδ hδ (glTwist σ n hσ) ec ei
      (fun g x => by rw [← eqX]; exact X.equivariant m g x) S hS r ex
    let j := (X.chainMap Y s.i).induced hx hy
    intro x
    change hy.signedOp (j x) = r • j (S x)
    rw [hx.natural hy (X.degreeMap Y s.i m).toLinearMap j
      (fun v => ((X.chainMap Y s.i).induced_apply hx hy v).symm)
      (X.degreeMap_op Y s.i s.left s.sub m), hsub, LinearMap.smul_apply, map_smul]
    rfl
  · have hquot := hz.signedOp_eq_of_trace μ haπ hπ (glTwist σ n hσ) ec ei
      (fun g x => by rw [← eqZ]; exact Z.equivariant m g x) A hA β ez
    let q := (Y.chainMap Z s.q).induced hy hz
    intro y
    change q (hy.signedOp y) = β • A (q y)
    rw [← hy.natural hz (Y.degreeMap Z s.q m).toLinearMap q
      (fun v => ((Y.chainMap Z s.q).induced_apply hy hz v).symm)
      (Y.degreeMap_op Z s.q s.right s.quot m), hquot, LinearMap.smul_apply]
    rfl

/-- The same construction using a single detecting lift at each end.
Both trace identities are evaluated with the specified GL Haar measure. -/
def signedOfDetects (s : Sequence X Y Z) (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    (hp : letI := D.topology; Y.θ.toMulEquiv = glTwist σ n hσ)
    (hx : letI := D.topology; X.traceDiagram.Resolves m pX)
    (hy : letI := D.topology; Y.traceDiagram.Resolves m pY)
    (hz : letI := D.topology; Z.traceDiagram.Resolves m pZ)
    (hδ : δ.IsIrreducible) (hπ : π.IsIrreducible) (hI : ScalarEnd I)
    (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W)
    (hS : ∀ g u, S (δ g u) = δ (glTwist σ n hσ g) (S u))
    (hA : ∀ g w, A (π g w) = π (glTwist σ n hσ g) (A w)) (r β : ℂ) :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    letI := D.generalLinearTopologicalGroup n
    letI := D.generalLinearT2Space n
    letI := D.generalLinearLocallyCompactSpace n
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier n
    letI := borel (GeneralLinear n E.Carrier)
    letI : BorelSpace (GeneralLinear n E.Carrier) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure]
      (_haδ : IsAdmissible δ) (_haπ : IsAdmissible π),
      X.traceDiagram.Detects m pX S.toLinearMap r →
      Z.traceDiagram.Detects m pZ A.toLinearMap β →
      MixedOperators.Signed (s.extension hx hy hz hδ hπ hI) (glTwist σ n hσ) r β S A := by
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.generalLinearTopologicalGroup n
  letI := D.generalLinearT2Space n
  letI := D.generalLinearLocallyCompactSpace n
  letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier n
  letI := borel (GeneralLinear n E.Carrier)
  letI : BorelSpace (GeneralLinear n E.Carrier) := ⟨rfl⟩
  intro μ hμ haδ haπ ex ez
  have eqY (g) : Y.θ g = glTwist σ n hσ g := DFunLike.congr_fun hp g
  have eqX (g) : X.θ g = glTwist σ n hσ g := by rw [s.left, eqY]
  have eqZ (g) : Z.θ g = glTwist σ n hσ g := by rw [← s.right, eqY]
  exact s.signed σ hσ hp hx hy hz hδ hπ hI S A hS hA r β μ haδ haπ
    (X.traceDiagram.alternating_signed μ m hδ haδ pX hx (glTwist σ n hσ) S.toLinearMap
      (fun g x => by rw [← eqX]; exact X.equivariant m g x) hS r ex)
    (Z.traceDiagram.alternating_signed μ m hπ haπ pZ hz (glTwist σ n hσ) A.toLinearMap
      (fun g x => by rw [← eqZ]; exact Z.equivariant m g x) hA β ez)

end Langlands.Endoscopy.TwistedAubert.GLComplex.Sequence
