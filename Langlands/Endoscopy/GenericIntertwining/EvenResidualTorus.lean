import Langlands.Endoscopy.GenericIntertwining.EvenDiscriminant
import Langlands.Endoscopy.GenericIntertwining.PadicEvenBlocks

/-! # The residual standard block of an even orthogonal Levi parameter -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter ArtinBlocks
open EvenOrthogonal.MatrixModel _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open scoped Langlands.PadicField.CanonicalLocalField Classical

universe u

/-- A representative of the residual packet parameter determines the torus
values on the residual axes. They give the full labelled standard diagonal,
including the diagram character at the positive flipped axis. -/
def EvenResidualTorusStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (d : F.Carrierˣ)
    (z : AlgebraicClosure F.Carrier), z ^ 2 = algebraMap F.Carrier _ d.val →
  ∀ (ψ : AdditiveCharacter F (baseExtension F))
    (S : PadicClassical.Splitting F (baseExtension F) ψ), S.ForDiscriminant d z →
  ∀ (η : Option (Quadratic (localWeilGroup F))), IsDiscriminantCharacter F d η →
  ∀ {m n : ℕ} (L : Levi .even n) (l : Fin n),
    (S ≠ .split → restrict L (axis l) = 0) →
    (standardLines L 0).card = (evenIndex m η).degree →
  ∀ (π : (evenIndex m η).Param) (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (evenIndex m η).degree)
    (φ : LRep .nonarchimedean (evenIndex m η).Weil (evenIndex m η).degree),
    RepresentsTemperedParameter (evenIndex m η) π φ →
    (∀ (g : (evenIndex m η).Weil) (x : SL₂),
      φ.val (g,x) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ g),x)) →
  ∀ w : ClassicalReflection.Tower.base F,
    ∃ t₀ : Lattice n →+ Additive ℂˣ, ∀ t : Lattice n →+ Additive ℂˣ,
      (∀ j, restrict L (axis j) = 0 → t (axis j) = t₀ (axis j)) →
      IndexedDiagonal (φ₀.val (w,1)) (fun a : ↥(standardLines L 0) =>
        ((t a.val).toMul : ℂ) * (SignedOrbit.character S.sign (decide (0 < a.val l)) w : ℂ))

end Langlands.Endoscopy.GenericIntertwining
