import Langlands.Endoscopy.CoTempered.ComponentTransferStatement
import Langlands.Endoscopy.CoTempered.EvenComparison
import Langlands.Endoscopy.CoTempered.EvenConjugates

/-! # Exponent implications for full even orthogonal matrix groups -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even.FullSystem
open CoTempered
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v

/-- The two exponent consequences for a given system on the full matrix group.
The rational realization and its charts concern the special subgroup. -/
def Consequences {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}
    {C : ClassicalParabolics F.Carrier (fullPoints m d)} (S : C.ComponentSystem (special m d))
    (D : CoTempered.RationalRealization F.Carrier (special m d)) (T : LocalFieldData F.Carrier) :
    Prop :=
  ∀ R : S.Charts D,
    (∀ π : SmoothRep.{0,u,max (u+1) v} ℂ (fullPoints m d),
      π.IsIrreducible → D.TemperedRestriction π → C.CasselmanNonnegative T π) ∧
    (R.Opposition → ∀ π π' : SmoothRep.{0,u,max (u+1) v} ℂ (fullPoints m d),
      π.IsIrreducible → π.IsAdmissible → π'.IsIrreducible → π'.IsAdmissible →
      D.AubertRestriction π π' → C.AubertExponentReflection T π π')

/-- Full even orthogonal specialization for the standard parabolics and their conjugates. -/
def ExponentStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (D : CoTempered.RationalRealization F.Carrier (special m d)) (T : LocalFieldData F.Carrier),
    T.topology = PadicField.CanonicalLocalField.topology F →
    Consequences.{u,v} (system m d) D T ∧ Consequences.{u,v} (allSystem m d) D T

end Langlands.Endoscopy.ClassicalTits.Even.FullSystem
