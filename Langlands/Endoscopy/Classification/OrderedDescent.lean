import Langlands.Endoscopy.Classification.OrderedLevi
import Langlands.Endoscopy.Classification.LocalPrincipalDescent

/-! # Measured orbit extensions for the ordered constant terms -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis MeasureTheory SimultaneousTransfer PrincipalCuts
open scoped Classical
universe u v w i g r o a

namespace LocalGroup

/-- The actual open subgroup with the restricted measure. -/
def acted (L : LocalGroup.{g}) (H : OpenSubgroup L.X) : LocalGroup.{g} where
  X := H.toSubgroup
  lc := H.isOpen.locallyCompactSpace
  haar := Cut.measure L H
  isHaar := Cut.haar L H
  identity := L.identity.comap H.toSubgroup.subtype continuous_subtype_val

variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X}

/-- View the cut as ordinary parabolic descent on the acting group. -/
def Cut.descent (C : Cut L H) : Descent (L.acted H) 1 C.leviGroup 1 :=
  letI := C.sc
  { chart := C.chart
    inclusion := fun m => (C.embedding m).trans (C.inclusion m).symm
    measures := C.iwasawa
    constant := C.chart.constantTest 1 continuous_const
    formula := fun _ _ => rfl }

attribute [local instance high] TwistedSpace.quotientMeasurableSpace LocalGroup.conjugation

/-- Orbit values divided by their normalizing discriminants are unchanged under
a measure-preserving change of representative. -/
def CompatibleValues {G : LocalGroup.{g}} (v : Orbit G 1 → ℂ) : Prop :=
  ∀ A B : Orbit G 1,
    letI := A.second
    let T := TwistedSpace.ofAut (1 : MulAut G.X)
    ∀ e : QuotientIntegration.LeftQuotient (T.centralizer A.point) ≃ᵐ
        QuotientIntegration.LeftQuotient (T.centralizer B.point),
      MeasurePreserving e A.measure.ν B.measure.ν →
      (∀ h k : G.X, e (Quotient.mk _ h) = Quotient.mk _ k → T.conj h A.point = T.conj k B.point) →
      (B.discriminant : ℂ) * v A = (A.discriminant : ℂ) * v B

/-- Identify each connected conjugacy orbit and its quotient measure with an
ordinary orbit in the chosen coordinates. -/
structure Measured (G : LocalGroup.{g}) (ι : G.X → L.X) (R : L.ConjugacyRow) where
  orbit : Fin R.count → Orbit G 1
  quotient : ∀ j,
    letI := L.conjugation
    letI := (R.term j).space
    letI := (orbit j).second
    ∃ e : QuotientIntegration.LeftQuotient (MulAction.stabilizer L.identity.toSubgroup (R.term j).x) ≃ᵐ
        QuotientIntegration.LeftQuotient ((TwistedSpace.ofAut (1 : MulAut G.X)).centralizer (orbit j).point),
      MeasurePreserving e (R.term j).ν (orbit j).measure.ν ∧
      ∀ q h, e q = Quotient.mk _ h → ActionOrbital.orbitFunction L.identity.toSubgroup
        (R.term j).x id q = ι ((TwistedSpace.ofAut (1 : MulAut G.X)).conj h (orbit j).point)

namespace Measured
variable {G : LocalGroup.{g}} {ι : G.X → L.X} {R : L.ConjugacyRow} (A : Measured G ι R)

/-- The original row weights include the normalizing discriminants. -/
def sum (v : Fin R.count → ℂ) : ℂ :=
  ∑ j, ((R.term j).weight / ((A.orbit j).discriminant : ℂ)) * v j

/-- Evaluate a formal coefficient row against arbitrary orbit labels. -/
def eval (v : Orbit G 1 → ℂ) : ℂ := A.sum (v ∘ A.orbit)

end Measured

abbrev Ambient (H : OpenSubgroup L.X) (R : L.ConjugacyRow) :=
  Measured (L.acted H) H.toSubgroup.subtype R

abbrev OnLevi (C : Cut L H) (R : C.leviGroup.ConjugacyRow) :=
  Measured C.leviGroup id R

abbrev orbitCount (L : LocalGroup.{g}) (R : L.ConjugacyRow) := R.count

/-- An extension for each rational orbit, with the quotient normalization
and the Jacobian of the unipotent commutator fixed by the cut. -/
structure Extension {C : Cut L H} {R : C.leviGroup.ConjugacyRow} (A : OnLevi C R) where
  lift : Fin (orbitCount C.leviGroup R) → Orbit (L.acted H) 1
  extendsOrbit : ∀ j, C.descent.Extends (A.orbit j) (lift j)

def Extension.eval {C : Cut L H} {R : C.leviGroup.ConjugacyRow} {A : OnLevi C R}
    (E : Extension A) (v : Orbit (L.acted H) 1 → ℂ) : ℂ := A.sum (v ∘ E.lift)

end LocalGroup

namespace PacketTable.Transfers
open LocalGroup
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

/-- The extended Levi coefficients agree with the same finite linear combination
of group rows on the source and on the ordered product. -/
def OrderedCuts.MeasuredDescent (Y : OrderedCuts D x s) : Prop :=
  ∃ (S : ∀ δ, Ambient (B.acting x s) (Y.groupOrbits.source δ))
    (P : ∀ δ, Ambient (B.acting (D.choice x s).pos.key 0) (Y.groupOrbits.pos δ))
    (N : ∀ δ, Ambient (B.acting (D.choice x s).neg.key 0) (Y.groupOrbits.neg δ)),
    ∀ p z (γ : (Y.leviOrbits p z).Regular),
    ∃ (A : OnLevi (Y.ambient.cut p) ((Y.leviOrbits p z).source γ))
      (Bp : OnLevi (Y.pos.cut (Y.rows.target p z).1) ((Y.leviOrbits p z).pos γ))
      (Bn : OnLevi (Y.neg.cut (Y.rows.target p z).2) ((Y.leviOrbits p z).neg γ))
      (E : Extension A) (F : Extension Bp) (G : Extension Bn) (c : Y.groupOrbits.Regular →₀ ℂ),
      (∀ v, CompatibleValues v → E.eval v = c.sum fun δ a => a * (S δ).eval v) ∧
      (∀ v w, CompatibleValues v → CompatibleValues w →
        F.eval v * G.eval w = c.sum fun δ a => a * ((P δ).eval v * (N δ).eval w))

/-- The measured criterion implies the descent identity on constant terms. -/
def OrderedDescentStatement : Prop :=
  (∀ {G : LocalGroup.{g}} (f : SchwartzBruhat G.X),
    CompatibleValues (G := G) (fun A => A.value f)) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s), Y.MeasuredDescent → Y.Descent)

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
