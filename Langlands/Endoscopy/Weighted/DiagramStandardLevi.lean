import Langlands.Endoscopy.Weighted.DiagramLeviCover
import Langlands.GroupScheme.Torus.LatticeBaseInvariants

/-! # The rational standard Levi of a fixed dominant cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The ordinary Galois action already preserves the chosen chamber. -/
def DiagramPinned.RationalChamber (p : DiagramPinned F K) : Prop :=
  ∀ σ : K ≃ₐ[F] K, p.pin.galoisAction σ = (pinningStar p.pin σ).val

/-- A standard Levi over the base field, with its full torus and its
inclusion on absolute roots. The cocharacter is allowed to be central. -/
structure DiagramStandardFace (p r : DiagramPinned F K) (ν : p.datum.Y) where
  cochar : cocharacterLattice p.pin.torus
  lift : cocharacterLattice.baseChange (algebraBaseMap F K) p.pin.torus cochar = ν
  incl : r.group ⟶ p.group
  centralizer : (Dynamic.centralizer
    (CommGroupScheme.groupHom cochar ≫ p.pin.inclusion)).IsRepresentedBy incl
  split : ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ p.group),
    IsSplitSubtorus a ∧ (torusCentralizer a).IsRepresentedBy incl
  chamber : r.RationalChamber
  push : r.datum.Y ≃ₗ[ℤ] p.datum.Y
  torus : IsLeviTorusMap (p := r) (n := p) incl push.toLinearMap
  pull : p.datum.X ≃ₗ[ℤ] r.datum.X
  pairing : ∀ χ y, r.datum.datum.toLinearMap (pull χ) y =
    p.datum.datum.toLinearMap χ (push y)
  index : r.datum.I ↪ p.datum.I
  image : Set.range index = {i | p.datum.datum.root' i ν = 0}
  simple : ∀ i, i ∈ r.datum.simple ↔ index i ∈ p.datum.simple
  roots : ∀ i, pull (p.datum.datum.root (index i)) = r.datum.datum.root i
  coroots : ∀ i, push (r.datum.datum.coroot i) = p.datum.datum.coroot (index i)
  star : ∀ (σ : K ≃ₐ[F] K) χ, pull ((pinningStar p.pin σ).val.weightEquiv χ) =
    (pinningStar r.pin σ).val.weightEquiv (pull χ)

/-- Realize the zero face over the original field with the given torus
identification and the restricted positive roots. -/
def DiagramStandardLeviStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (p : DiagramPinned F K) (ν : p.datum.Y),
    p.RationalChamber → (∀ i ∈ p.datum.simple, 0 ≤ p.datum.datum.root' i ν) →
    (∀ σ : K ≃ₐ[F] K, (pinningStar p.pin σ).val.coweightEquiv ν = ν) →
    ∃ r : DiagramPinned F K, Nonempty (DiagramStandardFace p r ν)

end Langlands.Endoscopy.Weighted
