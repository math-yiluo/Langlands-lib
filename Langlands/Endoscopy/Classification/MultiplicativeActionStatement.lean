import Langlands.Endoscopy.Classification.NormalizerGroup

/-! # The finite group action by paired normalized self-intertwiners

AGIKMS §§1.10 and 6.2, KMSW Lemma 2.5.3, Arthur (2.3.28) and (2.4.2). -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical

universe u v w i g r o a

namespace ParabolicModel
variable {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] {A : ParabolicModel G M}
    {V : Type r} [AddCommGroup V] [Module ℂ V] {U : Type r} [AddCommGroup U] [Module ℂ U]

/-- Induction of a Levi intertwining map: it acts on the values of sections. -/
def inflate {σ : Representation ℂ M V} {τ : Representation ℂ M U}
    (e : σ.IntertwiningMap τ) : (A.ind σ).IntertwiningMap (A.ind τ) :=
  Langlands.Induction.smoothInducedMap A.P (twistIntertwining A.half.toMonoidHom
    { toLinearMap := e.toLinearMap
      isIntertwining' := fun q => e.isIntertwining' (A.project q) })

end ParabolicModel

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators)
    {x : Key K} (p : B.Presentation x)

/-- The Levi representation `wπ = π ∘ Ad(w̃)⁻¹`, on the space of `π`. -/
abbrev translate (w : p.Weyl) (c : p.Class) :=
  (R.linear.inducing p c).comp (R.lift p w).act.symm.toMonoidHom

/-- The space of sections of the actual induced representation `I_P(π)`. -/
abbrev Space (c : p.Class) :=
  Langlands.Induction.SmoothFunctions (R.model p).P
    (Langlands.twist (R.model p).half.toMonoidHom
      ((R.linear.inducing p c).comp (R.model p).project))

/-- The normalized operator of the trivial Weyl element is the identity on sections. -/
def NormalizedUnit (c : p.Class) : Prop :=
  ∀ (f : R.Space p c) (g : (B.group x).X), (R.normalized p 1 c f).1.1 g = f.1.1 g

/-- Normalized operators `R_P(w, w'π)` on the inductions of the Weyl translates `w'π`. -/
structure Translates (c : p.Class) where
  op : ∀ w w' : p.Weyl, ((R.model p).ind (R.translate p w' c)).IntertwiningMap
    ((R.model p).ind ((R.translate p w' c).comp (R.lift p w).act.symm.toMonoidHom))

namespace Translates
variable {R p} {c : p.Class} (T : R.Translates p c)

/-- The normalized operator commutes with induced isomorphisms of inducing representations. -/
def Natural : Prop :=
  ∀ (w w' : p.Weyl) (e : Representation.Equiv (R.translate p w' c) (R.linear.inducing p c))
    f g,
    (R.normalized p w c (ParabolicModel.inflate e.toIntertwiningMap f)).1.1 g =
      e ((T.op w w' f).1.1 g)

/-- The composition formula `R_P(ww', π) = R_P(w, w'π) R_P(w', π)`. -/
def Composes : Prop :=
  ∀ (w w' : p.Weyl) (f : R.Space p c) g,
    (R.normalized p (w * w') c f).1.1 g = (T.op w w' (R.normalized p w' c f)).1.1 g

end Translates

/-- The paired extensions on the inducing space compose along the direct product law. -/
def ExtensionMultiplicative (c : p.Class) : Prop :=
  ∀ (a a' : (B.P p.residual).family.Full) (w w' : p.Weyl) v,
    (R.extension p (w * w') (a + a') c).toLinearEquiv v =
      (R.extension p w a c).toLinearEquiv ((R.extension p w' a' c).toLinearEquiv v)

/-- AGIKMS §§1.10 and 6.2, KMSW Lemma 2.5.3: the paired normalized
self-intertwiners of the words factor through a homomorphism from `𝒩`. -/
def MultiplicativeActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (c : p.Class),
    R.NormalizedUnit p c → (∃ T : R.Translates p c, T.Natural ∧ T.Composes) →
    R.ExtensionMultiplicative p c →
    ∃ ρ : p.Normalizer →* Module.End ℂ (R.Space p c),
      ∀ u : p.Word, (R.selfMap p u c).toLinearMap = ρ (p.word u)

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
