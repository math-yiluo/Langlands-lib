import Langlands.Endoscopy.Weighted.CommonDescent
import Langlands.Endoscopy.Weighted.DescentReindexProof
import Langlands.Endoscopy.Weighted.EllipticParametersProof

/-! # Both descent sums in the same centre coordinates: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v w l k

namespace EllipticDiagram

variable {T : Type u} {B : Type v} {E : Type w} {Λ : Type l}
  [CommGroup T] [CommGroup B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : EllipticDiagram.{u,v,w,l,k} T B E Λ}
  {Z : ∀ q, D.Epsilon q → Subgroup T} {x : D.Common} {P : FixedCenterDiagram T B}

namespace RealizesCenters

variable (h : D.RealizesCenters Z x P)
include h

/-- The fibre index of the fixed centre diagram is the fibre index of the
projection at the barred Levi of `x`. -/
theorem fiberIndex_eq : P.fiberIndex = (D.proj x.val.2).fiberIndex := by
  unfold FixedCenterDiagram.fiberIndex LiftProjection.fiberIndex
  rw [h.fixedAmbient, h.barredFixed, h.projection, h.fixedLevi]

/-- The barred ambient index is the centre index of the projected lift, which
is nonzero by the barred ellipticity condition (10) defining `Common`. -/
theorem barredIndex_ne_zero : P.barL.relIndex P.barLs ≠ 0 := by
  rw [h.barredAmbient, h.barredInduced]
  exact x.property.2.1

/-- The barred coefficient of the fixed centre diagram, in terms of the
coefficient of the projected elliptic lift and the fibre index. -/
theorem cI_eq (d : ℝ) :
    P.cI d = d * (((D.barred x.val.2).coefficient (D.eI x).2.val : ℚ) : ℝ) /
      ((D.proj x.val.2).fiberIndex : ℝ) := by
  rw [FixedCenterDiagram.cI, h.fiberIndex_eq, h.barredLevi, h.barredEndoscopic,
    h.barredAmbient, h.barredInduced]
  simp only [EndoscopicLifts.coefficient, EndoscopicLifts.leviIndex,
    EndoscopicLifts.ambientIndex, centerIndex, Rat.cast_div, Rat.cast_natCast]
  rfl

/-- The epsilon coefficient of the fixed centre diagram, in terms of the
coefficient of the source elliptic lift and the stable descent coefficient. -/
theorem cJ_eq (d : ℝ) :
    P.cJ d = ((D.twisted.coefficient (D.eJ x).1 : ℚ) : ℝ) *
      stableDescentCoeff d (D.twisted.induced x.val.1) D.twisted.M'
        (Z x.val.1 (D.forward x.val.1 x.val.2)) := by
  rw [FixedCenterDiagram.cJ, h.ambient, h.levi, h.endoscopicLevi, h.induced,
    h.epsilonLevi]
  simp only [EndoscopicLifts.coefficient, EndoscopicLifts.leviIndex,
    EndoscopicLifts.ambientIndex, centerIndex, Rat.cast_div, Rat.cast_natCast,
    stableDescentCoeff]
  rfl

end RealizesCenters
end EllipticDiagram

/-- `CommonDescentStatement` follows from the reindexing of the two descent
sums, applied to the common parameters with fibre size the fibre index of the
projection. -/
theorem commonDescent_of_reindex (hR : DescentReindexStatement.{u, v, max u l, l, k}) :
    CommonDescentStatement.{u, v, w, l, k} := by
  intro T B E Λ _ _ _ _ _ _ D _ _ _ _ hc hp Z P hZ
  obtain ⟨hJ, hI, hfib, hfin, -, -, -, hd⟩ :=
    ellipticParameters.{u, v, w, l, k} T B E Λ D hc hp
  have hfinJ : Finite D.J := Finite.of_surjective D.eJ hJ.2
  refine ⟨fun x => ⟨(hZ x).barredIndex_ne_zero, ?_, hd x⟩, fun sI sJ => ?_⟩
  · rw [(hZ x).fiberIndex_eq]
    exact hfin hfinJ (D.eI x)
  · obtain ⟨h1, h2⟩ := hR D.twisted D.barred D.Epsilon D.dI D.dJ Z
      (fun L => (D.proj L).fiberIndex) D.eI D.eJ hI hfib hJ sI sJ
    refine ⟨h1.trans (Finset.sum_congr rfl fun x _ => ?_),
      h2.trans (Finset.sum_congr rfl fun x _ => ?_)⟩
    · rw [(hZ x).cI_eq]
      rfl
    · rw [(hZ x).cJ_eq, hd x]
      rfl

/-- The expansions (16) of both descent sums in the common centre coordinates,
with nonvanishing of the barred ambient and fibre indices and equality of the
two determinants. -/
theorem commonDescent : CommonDescentStatement.{u, v, w, l, k} :=
  commonDescent_of_reindex descentReindex.{u, v, max u l, l, k}

end Langlands.Endoscopy.Weighted
