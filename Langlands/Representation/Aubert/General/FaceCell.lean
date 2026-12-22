import Langlands.Representation.Aubert.General.FaceRange
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport

/-! # Transport of the open-cell unit to a conjugated face -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General.FaceStage.Comparison
open CutComplex Jacquet.Localization
variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G} (E : Comparison C D)
  {P U : Subgroup G} (d : IsSemidirectDecomposition P E.M U) (hc : IsClosed (U : Set G))
  (η : 𝟭 (SmoothRep.{0,uG,max uI uG uV} ℂ E.M) ⟶
    normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed ⋙ jacquetFunctor d hc)

/-- Express the unit on the literal Levi in the coordinates of the inner group. -/
def cellUnit : 𝟭 (SmoothRep.{0,uG,max uI uG uV} ℂ B) ⟶
    E.induce.{uI,uG,uV} ⋙ coarseJacquet d hc E.b :=
  (SmoothRep.pullbackEquivalence.{uG,uG,max uI uG uV} E.b).counitIso.inv ≫
    Functor.whiskerRight (Functor.whiskerLeft (SmoothRep.pullbackFunctor E.b.symm) η)
      (SmoothRep.pullbackFunctor E.b)

omit [LinearOrder ι] in
theorem cellUnit_apply (Y : SmoothRep.{0,uG,max uI uG uV} ℂ B) (v : Y) :
    SmoothRep.hom ((E.cellUnit.{uI,uG,uV} d hc η).app Y) v =
      SmoothRep.hom (η.app (SmoothRep.pullback E.b.symm Y)) v := rfl

variable [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))

/-- The signed Jacquet comparison in the inner coordinates, from a unit on the
literal Levi. -/
abbrev cellMap (k : ℕ) := E.jacquetMap.{uI,uG,uV} hQ d hc E.b (E.cellUnit d hc η) k

/-- A section in a face summand contributes to the image when translation by
`E.n` puts its support in the coarse open cell. -/
theorem cellMap_range
    (hη : ∀ (Y : SmoothRep.{0,uG,max uI uG uV} ℂ E.M)
        (f : (normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed).obj Y),
      (∀ y : G, Induction.eval E.Q (inducingRepresentation E.dec E.closed Y) f y ≠ 0 →
        ∃ q ∈ E.Q, ∃ u ∈ U, y = q * u) →
      ∃ v : Y, SmoothRep.hom (η.app Y) v = Jacquet.Localization.mk
        ((normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed).obj Y).representation U 1 f)
    (A : SmoothRep.{0,uG,max uI uG uV} ℂ G) {k : ℕ} (s : {s : Finset ι // s.card = k})
    (F : (E.targetTerm.{uI,uG,uV} s.val).obj A)
    (hF : ∀ g : G,
      termEval.{uG,max uI uV} (D.dec (face E.e s.val)) (D.closed (face E.e s.val)) A F g ≠ 0 →
        ∃ q ∈ E.Q, ∃ u ∈ U, E.n * g = q * u) :
    ∃ v : (terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj A),
      SmoothRep.hom ((E.cellMap.{uI,uG,uV} d hc η hQ k).app A) v =
        Jacquet.Localization.mk ((terminal.{uI,uG,uV} D (Fintype.card κ - Fintype.card ι + k)).obj A).representation U 1
          (SmoothRep.hom ((intoTerminal.{uI,uG,uV} D (faceIndex E.e s)).app A) F) := by
  let S : Set G := {y | ∃ q ∈ E.Q, ∃ u ∈ U, y = q * u}
  refine E.jacquetMap_range.{uI,uG,uV} hQ A s d hc E.b (E.cellUnit.{uI,uG,uV} d hc η)
    S ?_ ?_ F ?_
  · rintro z _ ⟨q, hq, u, hu, rfl⟩
    exact ⟨_, E.Q.mul_mem (E.dec.levi_le (E.b z).property) hq, u, hu, (mul_assoc _ _ _).symm⟩
  · intro Y f hf
    obtain ⟨v, hv⟩ := hη (SmoothRep.pullback E.b.symm Y) f
      (fun y hy => by by_contra h; exact hy (hf y h))
    exact ⟨v, (E.cellUnit_apply.{uI,uG,uV} d hc η Y v).trans hv⟩
  · intro g hg
    by_contra h
    exact hg (hF g h)

end Langlands.Aubert.General.FaceStage.Comparison
