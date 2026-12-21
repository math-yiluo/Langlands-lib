import Langlands.Endoscopy.Weighted.DiagramDominantLevi
import Langlands.Endoscopy.Weighted.DiagramStandardLevi
import Langlands.Endoscopy.Weighted.DiagramInnerClass

/-! # The elliptic Levi with the forward Weyl action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalDuality

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p : DiagramPinned F K} {L : DiagramLieData m a h b g}

/-- Restrict the comparison with the ambient cover after changing its
torus identification by a Weyl element. -/
structure DiagramForwardEllipticFace (I : DiagramInnerData L p) (r : DiagramPinned F K) where
  w : p.datum.datum.weylGroup
  ν : p.datum.Y
  dominant : ∀ i ∈ p.datum.simple, 0 ≤ p.datum.datum.root' i ν
  fixed : ∀ σ : K ≃ₐ[F] K, (pinningStar p.pin σ).val.coweightEquiv ν = ν
  face : DiagramStandardFace p r ν
  small : DiagramInnerData L r
  inner : ∀ y, face.push (small.inner y) = w.val.coweightEquiv.symm (I.inner y)
  pull : ∀ x, small.pull (face.pull x) = I.pull (w.val.weightEquiv.symm x)
  roots : ∀ i, face.index (small.index i) = w.val.indexEquiv (I.index i)
  ambient : ∀ i, small.ambient i = I.ambient (w.val.indexEquiv.symm (face.index i))
  centralizer : Set.range face.index =
    {i | ∀ x : r.datum.X, small.pull x ∈
      fixedDualCocharacters h.datum (pinningStar h.pin) Set.univ →
      p.datum.datum.coroot' i (face.pull.symm x) = 0}
  elliptic : small.pull ⁻¹' fixedDualCocharacters h.datum (pinningStar h.pin) Set.univ =
    fixedDualCocharacters r.datum (pinningStar r.pin) Set.univ

/-- The centralizer of the connected fixed dual centre yields a
quasi-split rational Levi with an elliptic torus comparison. -/
def DiagramForwardEllipticLeviStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p : DiagramPinned F K} {L : DiagramLieData m a h b g}
    (I : DiagramInnerData L p), p.RationalChamber →
    ∃ r : DiagramPinned F K, IsQuasiSplit r.group ∧ Nonempty (DiagramForwardEllipticFace I r)

end Langlands.Endoscopy.Weighted
