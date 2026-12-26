import Langlands.Endoscopy.SimultaneousTransfer.InvariantBorel

/-! # Invariant regular cocharacters of automorphisms preserving a Borel pair

Over an algebraically closed field, an automorphism of a connected reductive group
that preserves a Borel pair `(B, T)` fixes a cocharacter of `T` that is regular and
dominant for `B`. This is the cocharacter form of the first step of the proof of
Labesse, *Stable twisted trace formula: elliptic terms* (2004), Lemma II.1.1, which
Labesse takes from Kottwitz–Shelstad, *Foundations of twisted endoscopy* (1999),
Theorem 1.1.A, a structure theorem of Steinberg, *Endomorphisms of linear
algebraic groups* (1968). The module states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme

/-- Over an algebraically closed field, every automorphism `a` of a connected
reductive group which preserves a Borel pair `(B, T)` fixes a cocharacter whose
parabolic is `B` and whose centralizer is `T`. No power of `a` needs to be inner,
unlike `InvariantBorelDirection.exists_of_inner_power`. -/
def InvariantBorelExistenceStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {G B : GroupScheme (Spec (CommRingCat.of K))}
    {T : CommGroupScheme (Spec (CommRingCat.of K))} {b : B ⟶ G} {t : T.toGrp ⟶ G}
    (a : G ≅ G) (e : B ≅ B) (d : T.toGrp ≅ T.toGrp),
    IsConnectedReductive G → IsBorelPair b t →
    b ≫ a.hom = e.hom ≫ b → t ≫ a.hom = d.hom ≫ t →
    Nonempty (InvariantBorelDirection a b t)

end Langlands.Endoscopy.SimultaneousTransfer
