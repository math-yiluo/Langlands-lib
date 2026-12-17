import Langlands.Ngo.Hitchin.DeltaConstancyProof
import Langlands.Ngo.Hitchin.DeltaSmoothFibreProof
import Langlands.Ngo.DeltaStrataProof
import Mathlib.Algebra.Group.PUnit

/-! # Vanishing on a pointed stratum with trivial deck groups -/

noncomputable section

universe u z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.PointedTopDefect

/-- The trivial groups acting on the same splitting cover by the identity
and through the unit section of the group scheme. -/
def trivialDeck {Y : Scheme.{u}} (P : Over Y) (Wₛ : GroupScheme Y) :
    DeckSections P Wₛ (1 : Unit →* MulAut Unit) where
  deck := 1
  coord := 1
  change _ _ := by simp [Aut.one_asIso]

/-- For the trivial groups, one smooth cameral fibre at a rational point
forces the geometric defect to vanish on the entire pointed stratum. -/
theorem trivial_defect
    (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    (hX : StacksIsProjective X.hom)
    (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
    (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (Wₛ : GroupScheme X.left) [IsFinite Wₛ.X.hom] [Etale Wₛ.X.hom]
    (ρ : SchemeAction Wₛ T) (hπ : ρ.IsInvariant π) (a : Parameter X C A) (m : A ⟶ X)
    (P : Over X.left) [IsFinite P.hom] [Etale P.hom]
    (L : Type z) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] :
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let U := regularBase X rs a
    let f := forgetToRegular X rs a π m
    let Δ := cameralDelta X rs a ρ π hπ P (trivialDeck P Wₛ)
      (1 : SemidirectProduct Unit Unit 1 →* (L ≃ₗ[ℤ] L))
    ∀ (N : Scheme.{u}) (p : N ⟶ U.left)
      (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
      ∀ (S : RadicialStratification (pointedNormalization X rs a π m p).hom)
        (i : S.strata.Index) (z : Spec (CommRingCat.of k) ⟶ (pointedBase X rs a π m).left),
        S.strata.label (z (IsLocalRing.closedPoint k)) = i →
        Smooth (pullback.snd
          ((cameralCover X π (regularParameter X rs a)).hom ≫ projection X U) (z ≫ f)) →
          ∀ y, S.strata.label y = i → deltaAtPoint U.left Δ (f y) = 0 := by
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro U f Δ N p M hM S i z hz hsm y hy
  let κ : SemidirectProduct Unit Unit 1 →* (L ≃ₗ[ℤ] L) := 1
  obtain ⟨he, hc⟩ := deltaConstantOnStrata k X hX A T C π rs Wₛ ρ hπ a m
    Unit Unit 1 P (trivialDeck P Wₛ) L κ (by simp)
  obtain ⟨d, hd⟩ := hc N p M hM S i
  calc
    deltaAtPoint U.left Δ (f y) = d := hd y hy
    _ = deltaAtPoint U.left Δ ((z ≫ f) (IsLocalRing.closedPoint k)) := (hd _ hz).symm
    _ = Δ k (z ≫ f) := deltaAtPoint_closedPoint Δ he k (z ≫ f)
    _ = 0 := cameralDeltaVanishesAtSmoothFibre _ X A T C π rs Wₛ ρ hπ a
      Unit Unit 1 P (trivialDeck P Wₛ) L κ k (z ≫ f) hsm

end Langlands.Ngo.Hitchin.PointedTopDefect
