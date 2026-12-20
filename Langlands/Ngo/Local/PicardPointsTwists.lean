import Langlands.Ngo.Counting.PicardPoints
import Langlands.GroupScheme.IntegralModel.BaseChangeHom
import Langlands.GroupScheme.IntegralModel.BaseChangeCoefficientHom
import Langlands.GroupScheme.Loop.ValuationLattice
import Langlands.GroupScheme.Loop.PicardExtension
import Langlands.GroupScheme.Loop.NeutralCosets

/-! # The integral point quotient and the framed geometric Picard functor -/

noncomputable section
universe u
open CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Local
open Counting

section

variable {K F : Type u} [Field K] [Field F] [ValuativeRel F]
  [ValuativeRel (LaurentSeries K)] [Algebra F (LaurentSeries K)] [ValuativeExtension F (LaurentSeries K)]
  {J : CommGroupScheme (Spec (CommRingCat.of F))}
  (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of ↥𝒪[LaurentSeries K]))
  (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b =
    Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K))
  (M N : IntegralModel ↥𝒪[F] F J.toGrp)

/-- The model over the power series ring given by the chosen identification
of the disc with the spectrum of the valuation ring. -/
abbrev geometricModel := (M.baseChangeValued (LaurentSeries K)).baseChangeModel b hb

/-- Pull an extension of the generic identity to the geometric disc. -/
def geometricModelMap (i : M.Hom N (𝟙 J.toGrp)) :
    (geometricModel b hb M).Hom (geometricModel b hb N) (𝟙 _) := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation (LaurentSeries K)) := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation (LaurentSeries K) (algebraMap F (LaurentSeries K) x) ≤
        ValuativeRel.valuation (LaurentSeries K) (algebraMap F (LaurentSeries K) y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  have f := i.baseChangeCoefficients ↥𝒪[LaurentSeries K] (LaurentSeries K)
  rw [CategoryTheory.Functor.map_id] at f
  exact f.baseChange b hb

/-- Compatibility on every generic rational representative. -/
def MatchesPicardPoints [IsCommMonObj (geometricModel b hb M).group.X]
    [Smooth (geometricModel b hb M).group.X.hom]
    (e : PicardPoints M (LaurentSeries K) ≃*
      (Picard.functorOfTwists (k := CommRingCat.of K) twistedTorsorStatement
        (geometricModel b hb M).group).obj (CommAlgCat.of K K)) : Prop :=
  ∀ x, e (Counting.picardClass M (LaurentSeries K) x) =
    picardLoop (k := CommRingCat.of K) twistedTorsorStatement (geometricModel b hb M).group
      (CommAlgCat.of K K) (rationalLoopEquiv (geometricModel b hb M) x)

end

set_option maxHeartbeats 1500000 in
/-- The geometric twist comparison is unique and commutes with projection
along any model map extending the identity on the generic fibre. -/
def PicardPointsTwistsStatement : Prop :=
  ∀ {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [ValuativeRel F]
    [ValuativeRel (LaurentSeries K)] [Algebra F (LaurentSeries K)] [ValuativeExtension F (LaurentSeries K)]
    {J : CommGroupScheme (Spec (CommRingCat.of F))}
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of ↥𝒪[LaurentSeries K])) [IsIso b]
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b =
      Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K))
    (M : IntegralModel ↥𝒪[F] F J.toGrp) [IsCommMonObj (geometricModel b hb M).group.X]
    [Smooth (geometricModel b hb M).group.X.hom],
    ∃ e, MatchesPicardPoints b hb M e ∧ (∀ e', MatchesPicardPoints b hb M e' → e' = e) ∧
    ∀ (N : IntegralModel ↥𝒪[F] F J.toGrp) [IsCommMonObj (geometricModel b hb N).group.X]
      [Smooth (geometricModel b hb N).group.X.hom] (i : M.Hom N (𝟙 J.toGrp)),
    let j := (geometricModelMap b hb M N i).hom
    ∃! p : PicardPoints M (LaurentSeries K) →* PicardPoints N (LaurentSeries K),
      (∀ x, p (Counting.picardClass M (LaurentSeries K) x) = Counting.picardClass N (LaurentSeries K) x) ∧
      Function.Surjective p ∧
      ∀ e', MatchesPicardPoints b hb N e' → ∀ z,
        e' (p z) = (picardExtension (k := CommRingCat.of K) twistedTorsorStatement j).app
          (CommAlgCat.of K K) (e z)

end Langlands.Ngo.Local
