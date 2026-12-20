import Langlands.Endoscopy.CoTempered.MixedSigned
import Langlands.Representation.Classification.SegmentHeadSupportGeneric

/-! # Comparing the two ends of a mixed GL sequence at a common degree -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear CoTempered CoTempered.MixedTransition BaseChange MeasureTheory HarmonicAnalysis
open CategoryTheory
universe u v t a c
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n : ℕ}
  {X Y Z : GLComplex.{u,v} D n} {B C : BlockShape n}

private theorem degree_le (hB : X.Supported B) (hC : X.Supported C)
    (hX : letI := D.topology; X.A.representation.IsIrreducible) :
    B.length - 1 ≤ C.length - 1 := by
  let := D.topology
  by_contra! h
  let := X.vanishes C hC _ h
  let := X.irreducible_last B hB hX
  let : Nontrivial (X.last (B.length - 1)).val :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n E.Carrier))
      (X.last (B.length - 1)).val.representation.asModule
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (X.last (B.length - 1)).val
  obtain ⟨a,rfl⟩ := (X.resolves B hB).2.2 x
  obtain ⟨b,rfl⟩ := (X.resolves B hB).2.2 y
  exact hxy (congrArg _ (Subsingleton.elim a b))

/-- Any support witnesses of an irreducible input give the same terminal degree. -/
theorem degree_eq (hB : X.Supported B) (hC : X.Supported C)
    (hX : letI := D.topology; X.A.representation.IsIrreducible) :
    B.length - 1 = C.length - 1 :=
  le_antisymm (degree_le hB hC hX) (degree_le hC hB hX)

/-- Subrepresentations and quotients have the same quasicuspidal cover. -/
theorem Sequence.supported (s : Sequence X Y Z) (hY : Y.Supported B) :
    X.Supported B ∧ Z.Supported B := by
  let := D.topology
  obtain ⟨σ,hσ,hqc,hsub⟩ := hY
  exact ⟨⟨σ,hσ,hqc,Classification.SegmentHeadSupport.isSubquotient_trans
      (SmoothRep.isSubquotient_iff_exists.mpr
        ⟨X.A, SmoothRep.ofHom s.i, 𝟙 _, s.inj, Function.surjective_id⟩) hsub⟩,
    ⟨σ,hσ,hqc,Classification.SegmentHeadSupport.isSubquotient_trans
      (SmoothRep.isSubquotient_iff_exists.mpr
        ⟨Y.A, 𝟙 _, SmoothRep.ofHom s.q, Function.injective_id, s.surj⟩) hsub⟩⟩

variable {W : Type c} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GeneralLinear n E.Carrier) W}

/-- A comparison with a specified twisted action on the terminal object, in
any degree given by a support witness. The intertwiner need only detect the
scalar on one vector of the complex. -/
def TerminalComparison (X : GLComplex.{u,v} D n) (π : Representation ℂ (GeneralLinear n E.Carrier) W)
    (A : W ≃ₗ[ℂ] W) (β : ℂ) : Prop :=
  letI := D.topology
  ∃ (C : BlockShape n)
    (t : (X.last (C.length - 1)).val.representation.IntertwiningMap π),
    X.Supported C ∧
      X.traceDiagram.Detects (C.length - 1) (t.comp (X.projection _)) A.toLinearMap β

/-- Realize the comparison on any prescribed support of the irreducible input. -/
theorem TerminalComparison.resolve {A : W ≃ₗ[ℂ] W} {β : ℂ}
    (h : X.TerminalComparison π A β) (hB : X.Supported B)
    (hX : letI := D.topology; X.A.representation.IsIrreducible) (hπ : π.IsIrreducible) :
    letI := D.topology
    ∃ f : (X.traceDiagram.ρ (B.length - 1)).IntertwiningMap π,
      X.traceDiagram.Resolves (B.length - 1) f ∧
      X.traceDiagram.Detects (B.length - 1) f A.toLinearMap β := by
  let := D.topology
  obtain ⟨C,t,hC,hdet⟩ := h
  rw [degree_eq hB hC hX]
  refine ⟨_, X.resolves_comp C hC hX hπ t ?_, hdet⟩
  obtain ⟨v,hv,_⟩ := hdet
  rintro rfl
  exact hv rfl

variable {F : Type t} [Field F] [Algebra F E.Carrier]

/-- Apply the two independent terminal comparisons to the actual sequence.
The middle term on the output side is the terminal quotient of `Y` itself. -/
theorem Sequence.signedOfComparisons (s : Sequence X Y Z)
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1) (hY : Y.Supported B) :
    letI := D.topology
    Y.θ.toMulEquiv = glTwist σ n hσ →
    X.A.representation.IsIrreducible → Z.A.representation.IsIrreducible →
    ScalarEnd (Y.last (B.length - 1)).val.representation →
    ∀ (U : SmoothRep.{0,u,a} ℂ (GeneralLinear n E.Carrier))
      (W : SmoothRep.{0,u,c} ℂ (GeneralLinear n E.Carrier)),
      U.representation.IsIrreducible → W.representation.IsIrreducible →
    ∀ (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W),
      (∀ g u, S (U.representation g u) = U.representation (glTwist σ n hσ g) (S u)) →
      (∀ g w, A (W.representation g w) = W.representation (glTwist σ n hσ g) (A w)) →
    ∀ (r β : ℂ), X.TerminalComparison U.representation S r →
      Z.TerminalComparison W.representation A β →
      ∃ e : Extension U.representation (Y.last (B.length - 1)).val.representation W.representation,
        Nonempty (MixedOperators.Signed e (glTwist σ n hσ) r β S A) := by
  let := D.topology
  intro hp hX hZ hI U W hU hW S A hS hA r β ex ez
  obtain ⟨hsX,hsZ⟩ := s.supported hY
  obtain ⟨pX,hx,dx⟩ := ex.resolve hsX hX hU
  obtain ⟨pZ,hz,dz⟩ := ez.resolve hsZ hZ hW
  have hy := s.middle hx.1 hz.1
  let := D.valuativeRel
  let := D.localField
  let := D.generalLinearTopologicalGroup n
  let := D.generalLinearT2Space n
  let := D.generalLinearLocallyCompactSpace n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier n
  let := borel (GeneralLinear n E.Carrier)
  let : BorelSpace (GeneralLinear n E.Carrier) := ⟨rfl⟩
  exact ⟨_, ⟨s.signedOfDetects σ hσ hp hx hy hz hU hW hI S A hS hA r β Measure.haar
    (glFiniteLengthAdmissibility E D n U (SmoothRep.hasFiniteLength_of_isIrreducible hU))
    (glFiniteLengthAdmissibility E D n W (SmoothRep.hasFiniteLength_of_isIrreducible hW))
    dx dz⟩⟩

end Langlands.Endoscopy.TwistedAubert.GLComplex
