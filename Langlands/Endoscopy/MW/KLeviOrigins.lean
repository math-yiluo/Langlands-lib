import Langlands.Endoscopy.MW.KLeviClasses

/-! # Change of rational origins on a real K-Levi space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

namespace KLeviSpace
variable {K : KSpace} (L : KLeviSpace K)

/-- All choices of rational origins on the given parabolic pairs. -/
abbrev Origins := ∀ i : L.support, (L.part i).toParabolicPair.Origin (K.θ i.val)

/-- Keep the support and pairs, changing only the rational coordinates. -/
def withOrigins (o : L.Origins) : KLeviSpace K where
  support := L.support
  nonempty := L.nonempty
  part i := ⟨(L.part i).toParabolicPair, o i⟩
  coherent := L.coherent
  exhaustive := L.exhaustive

end KLeviSpace

/-- The unique change preserving ambient points intertwines the two loci and
both conjugacy relations for arbitrary induced spaces in the two charts. -/
def KLeviOriginsStatement : Prop :=
  ∀ (K : KSpace) (L : KLeviSpace K) (o : L.Origins),
    let N := L.withOrigins o
    ∃ e : N.points ≃ L.points,
      (∀ p, L.embed (e p) = N.embed p) ∧
      (∀ f : N.points ≃ L.points, (∀ p, L.embed (f p) = N.embed p) → f = e) ∧
      (∃ b : ∀ i : L.support, rationalPoints (L.part i).M,
        ∀ i, L.embedAt i (b i) = (o i).z ∧
          (o i).actM = adjointAt (L.part i).origin.actM (b i) ∧
          ∀ x : rationalPoints (L.part i).M, e ⟨i, x⟩ = ⟨i, x * b i⟩) ∧
      ∀ (B : ∀ i, L.Cover i) (D : ∀ i, N.Cover i)
        (R : L.InducedSpace B) (S : N.InducedSpace D) (p : N.points),
        (S.toKSpace.Semisimple p ↔ R.toKSpace.Semisimple (e p)) ∧
        (S.toKSpace.StronglyRegular p ↔ R.toKSpace.StronglyRegular (e p)) ∧
        ∀ q : N.points,
          (S.toKSpace.Conjugate p q ↔ R.toKSpace.Conjugate (e p) (e q)) ∧
          (S.toKSpace.Stable p q ↔ R.toKSpace.Stable (e p) (e q))

end Langlands.Endoscopy.MW
