import Langlands.Endoscopy.GenericIntertwining.PadicParameterRealization
import Langlands.Correspondence.RankOneEpsilonCharacterTransport

/-! # Reading a classical frame over the bottom field of the common closure -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Correspondence

universe u v a l g d

/-- The bottom field acts on the splitting field via the given base field. -/
@[instance_reducible] def PadicClassical.baseAlgebra {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (K : Type l) [Field K] [Algebra F.Carrier K] : Algebra (baseExtension F).field K :=
  ((algebraMap F.Carrier K).comp
    (IntermediateField.botEquiv F.Carrier (AlgebraicClosure F.Carrier)).toRingEquiv.toRingHom).toAlgebra

/-- Transport the rational cocharacters to the bottom field used for the
local factors. This keeps the GL occurrence test and the lift discrepancy. -/
def PadicBaseFrameStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {k : Kind} {n : ℕ} {L : Levi k n}
    {K : Type l} [Field K] [Algebra F.Carrier K]
    {G : Type g} [Group G] [TopologicalSpace G] {U : Frame k n K G} {D : Parabolic G}
    (h : U.Realizes L D F.Carrier),
    letI := PadicClassical.baseAlgebra F K
    ∃ h' : U.Realizes L D (baseExtension F).field,
      (∀ (y : L.splitCenter) (t : (baseExtension F).fieldˣ),
        Frame.eval h' y t = Frame.eval h y (baseFieldUnitsEquiv F t)) ∧
      (∀ y : L.splitCenter, Frame.eval h' y (-1) = Frame.eval h y (-1)) ∧
      (∀ (τ : Lattice n →+ Additive ℂˣ) {V : Type d} [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ D.M V),
        GLBlocks.Occurs.{u,v,a,u,l,g,d} p L (baseExtension F).field U D τ π ↔
        GLBlocks.Occurs.{u,v,a,u,l,g,d} p L F.Carrier U D τ π) ∧
      ∀ {D' D'' : Parabolic G} {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''}
        {a b : Signed n} (q : Correction h a b r s t),
        ∃ q' : Correction h' a b r s t, q'.x = q.x ∧ q'.p = q.p

end Langlands.Endoscopy.GenericIntertwining
