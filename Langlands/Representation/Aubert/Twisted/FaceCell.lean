import Langlands.Representation.Aubert.General.FaceCell
import Langlands.Representation.Aubert.Twisted.StableCellLevel
import Langlands.Representation.Aubert.Twisted.FaceGenerators

/-! # Component action on the Jacquet comparison from the open cell -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.Twisted
open General General.FaceStage CutComplex Jacquet.Localization

variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- A scalar in a transport square survives normalized Jacquet restriction. -/
theorem LeviCompatibility.restrict_square {θ : G ≃ₜ* G} {σ : B ≃ₜ* B}
    {P M U : Subgroup G} {b : B ≃ₜ* M} (R : LeviCompatibility P U b θ σ)
    (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set G))
    {X X' Y Y' : SmoothRep.{0,uG,uV} ℂ G} (S : Transport θ X X') (T : Transport θ Y Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') (z : ℂ)
    (hs : ∀ x, T.lin (SmoothRep.hom f x) = z • SmoothRep.hom g (S.lin x))
    (v : (coarseJacquet d hu b).obj X) :
    (R.restrict d hu T).lin (SmoothRep.hom ((coarseJacquet d hu b).map f) v) =
      z • SmoothRep.hom ((coarseJacquet d hu b).map g) ((R.restrict d hu S).lin v) := by
  obtain ⟨x, rfl⟩ := mk_surjective X.representation U 1 v
  change Jacquet.Localization.mk Y'.representation U 1 (T.lin (SmoothRep.hom f x)) =
    z • Jacquet.Localization.mk Y'.representation U 1 (SmoothRep.hom g (S.lin x))
  rw [hs, map_smul]

namespace FaceAction

variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G}
  {E : Comparison C D} (H : FaceAction E)
  {X Y : SmoothRep.{0,uG,max uI uG uV} ℂ G} (T : Transport H.outer.θ X Y)

/-- Transport on the terminal quotient of the Jacquet restriction to the face Levi. -/
def innerTerminal (k : ℕ) :=
  Transport.onTerminal.{uI,uG,uV} C H.inner (H.restricted.{uI,uG,uV} T) k

variable [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))
  {P U : Subgroup G} (d : IsSemidirectDecomposition P E.M U) (hu : IsClosed (U : Set G))
  (R : LeviCompatibility P U E.b H.outer.θ H.inner.θ)

/-- The comparison in Levi coordinates has the exterior determinant whenever the
unit into restriction of induction commutes with the component action. -/
theorem cellMap_apply (η : 𝟭 (SmoothRep.{0,uG,max uI uG uV} ℂ E.M) ⟶
    normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed ⋙ jacquetFunctor d hu)
    (k : ℕ) (v : (terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj X))
    (hη : (R.restrict d hu (H.induced.{uI,uG,uV} T k)).lin
        (SmoothRep.hom ((E.cellUnit.{uI,uG,uV} d hu η).app
          ((terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj X))) v) =
      SmoothRep.hom ((E.cellUnit.{uI,uG,uV} d hu η).app
          ((terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj Y)))
        ((H.innerTerminal.{uI,uG,uV} T k).lin v)) :
    (R.restrict d hu (Transport.onTerminal.{uI,uG,uV} D H.outer T
        (Fintype.card κ - Fintype.card ι + k))).lin
      (SmoothRep.hom ((E.cellMap.{uI,uG,uV} d hu η hQ k).app X) v) =
    orientationSign H.outer.a (exteriorRoots E.e) •
      SmoothRep.hom ((E.cellMap.{uI,uG,uV} d hu η hQ k).app Y)
        ((H.innerTerminal.{uI,uG,uV} T k).lin v) := by
  have e := R.restrict_square d hu (H.induced.{uI,uG,uV} T k)
    (Transport.onTerminal.{uI,uG,uV} D H.outer T (Fintype.card κ - Fintype.card ι + k))
    ((E.terminalMap.{uI,uG,uV} hQ k).app X) ((E.terminalMap.{uI,uG,uV} hQ k).app Y)
    _ (H.terminalMap_apply.{uI,uG,uV} T hQ k)
    (SmoothRep.hom ((E.cellUnit.{uI,uG,uV} d hu η).app
      ((terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj X))) v)
  rw [hη] at e
  exact e

open MeasureTheory
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

variable (ν : Measure U) [ν.IsHaarMeasure] [ν.Regular]
  (hd : ∀ g : G, g ∈ E.Q → g ∈ U → g = 1)
  (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
    IsCompact (K : Set G) ∧ IsOppositeCellLevel E.Q U K ∧ K ≤ W)
  (hmod : ∀ m : E.M,
    ((HaarModulus.closedInverseHalfCharacter U hu E.M d.levi_le_normalizer m : ℂˣ) : ℂ) *
    ((HaarModulus.closedHalfCharacter E.N E.closed E.Q E.dec.le_normalizer
      ⟨m, E.dec.levi_le m.property⟩ : ℂˣ) : ℂ) *
    ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hu E.M
      d.levi_le_normalizer) m : ℂˣ) : ℂ) = 1)

/-- For the normalized open-cell unit and an involution, only the orientation
of the exterior roots contributes to the scalar. -/
theorem oppositeCellMap_apply (hθ : Function.Involutive H.outer.θ)
    (k : ℕ) (v : (terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj X)) :
    (R.restrict d hu (Transport.onTerminal.{uI,uG,uV} D H.outer T
        (Fintype.card κ - Fintype.card ι + k))).lin
      (SmoothRep.hom ((E.cellMap.{uI,uG,uV} d hu
        (oppositeCellUnit.{uG,max uI uV} E.dec E.closed hu d.levi_le_normalizer
          ν E.projection hd hcof hmod) hQ k).app X) v) =
    orientationSign H.outer.a (exteriorRoots E.e) •
      SmoothRep.hom ((E.cellMap.{uI,uG,uV} d hu
        (oppositeCellUnit.{uG,max uI uV} E.dec E.closed hu d.levi_le_normalizer
          ν E.projection hd hcof hmod) hQ k).app Y) ((H.innerTerminal.{uI,uG,uV} T k).lin v) :=
  H.cellMap_apply.{uI,uG,uV} T hQ d hu R
    (oppositeCellUnit.{uG,max uI uV} E.dec E.closed hu d.levi_le_normalizer
      ν E.projection hd hcof hmod) k v
    (LeviCompatibility.cell_unit.{uG,max uI uV} H.levi E.dec E.closed d hu
      ν E.projection hd hcof hmod R hθ (H.innerTerminal.{uI,uG,uV} T k) v)

end FaceAction
end Langlands.Aubert.Twisted
