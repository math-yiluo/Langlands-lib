import Langlands.Endoscopy.Weighted.DiagramLieParameter

/-! # Endoscopic transfer to the Levi in an inner form of the ambient cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalDuality
open scoped TensorProduct

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p : DiagramPinned F K}

/-- The torus comparison for the endoscopic datum of the inverse image
`p` of the Levi in the simply connected cover of the ambient derived group.
The inner identification goes from the barred ambient cover to `p`. -/
structure DiagramInnerData (L : DiagramLieData m a h b g) (p : DiagramPinned F K) where
  inner : L.E.Y ≃ₗ[ℤ] p.datum.Y
  pull : p.datum.X ≃ₗ[ℤ] h.datum.X
  pairing : ∀ χ y, h.datum.datum.toLinearMap (pull χ) y =
    p.datum.datum.toLinearMap χ (inner (L.C.h y))
  index : h.datum.I ↪ p.datum.I
  roots : ∀ i, pull (p.datum.datum.root (index i)) = h.datum.datum.root i
  coroots : ∀ i, inner (L.C.h (h.datum.datum.coroot i)) =
    p.datum.datum.coroot (index i)
  ambient : p.datum.I ↪ g.datum.I
  ambientRoot : ∀ j y, p.datum.datum.root' j (inner y) =
    g.datum.datum.root' (ambient j) (L.C.e y)
  star : ∀ σ : K ≃ₐ[F] K, ∃ w : p.datum.datum.weylGroup, ∀ χ,
    pull ((w.val * (pinningStar p.pin σ).val).weightEquiv χ) =
      (pinningStar h.pin σ).val.weightEquiv (pull χ)

namespace DiagramInnerData

variable {L : DiagramLieData m a h b g} (I : DiagramInnerData L p)

/-- Transport a barred Lie point by evaluating on pulled back characters. -/
def point (t : ToralPoint h.datum K) : ToralPoint p.datum K :=
  t.comp I.pull.toLinearMap

/-- Rational elements whose geometric orbit comes from a representative
of the given set of rational barred Lie elements. -/
def classOf (U : Set h.lie) : Set p.lie :=
  {X | ∃ t, (U ∩ stableToralClass h.pin t).Nonempty ∧
    X ∈ stableToralClass p.pin (I.point t)}

end DiagramInnerData

/-- The inner class is well defined on barred regular stable classes.
Its rational locus is allowed to be empty. -/
def DiagramInnerClassStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p : DiagramPinned F K} {L : DiagramLieData m a h b g}
    (I : DiagramInnerData L p),
    (∀ t t', toralOrbit Set.univ t = toralOrbit Set.univ t' →
      toralOrbit Set.univ (I.point t) = toralOrbit Set.univ (I.point t')) ∧
    (∀ t, IsFixedToralClass h.pin t → IsFixedToralClass p.pin (I.point t)) ∧
    ∀ u v w, ToralRegular (diagramToralPoint g.datum K
      (diagramSecondCoordinates K L.C (u, v, w))) →
      let t := L.barredPoint u v
      let U := stableToralClass h.pin t
      I.point t = diagramToralPoint p.datum K
        (((I.inner.toLinearMap.comp L.C.h.toLinearMap).baseChange K)
          (diagramBarredCoordinates K L.C (u, v))) ∧
      ToralRegular (I.point t) ∧ ToralRegular t ∧
      (U.Nonempty →
        IsFixedToralClass p.pin (I.point t) ∧
        I.classOf U = stableToralClass p.pin (I.point t) ∧
        (IsQuasiSplit p.group → (I.classOf U).Nonempty) ∧
        ∀ X ∈ I.classOf U, ∀ X', X' ∈ I.classOf U ↔ LieConjugateOver K X X')


end Langlands.Endoscopy.Weighted
