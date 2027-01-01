import Langlands.Endoscopy.MW.KLeviAssembly
import Langlands.Endoscopy.MW.KStable

/-! # Conjugacy classes of an induced real K-Levi space -/

open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW

/-- Independence of geometric and stable conjugacy from the induced frame,
with the change of variables on corrected conjugators and double cosets.
Ambient inclusion preserves geometric conjugacy. -/
def KLeviClassesStatement : Prop :=
  ∀ (K : KSpace) (L : KLeviSpace K) (B D : ∀ i, L.Cover i)
    (R : L.InducedSpace B) (S : L.InducedSpace D),
    (∀ p q : L.points,
      (R.toKSpace.Conjugate p q ↔ S.toKSpace.Conjugate p q) ∧
      (R.toKSpace.Stable p q ↔ S.toKSpace.Stable p q) ∧
      (R.toKSpace.Conjugate p q → K.Conjugate (L.embed p) (L.embed q))) ∧
    ∃ m, R.Change S m ∧ ∀ (p : L.points) (i : L.support) (y : L.Geo i),
      (y ∈ R.toKSpace.Y p i ↔ m i p.1 * y ∈ S.toKSpace.Y p i) ∧
      S.toKSpace.atConjugator p i (m i p.1 * y) = R.toKSpace.atConjugator p i y ∧
      ∀ z : L.Geo i, R.toKSpace.SameDouble p i y z ↔
        S.toKSpace.SameDouble p i (m i p.1 * y) (m i p.1 * z)

end Langlands.Endoscopy.MW
