import Langlands.Endoscopy.Transfer.StableSlice

/-! # Strong auxiliary rows in a semisimple slice -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

/-- Conjugacy by the full geometric stabilizer at the base point does
not identify two different geometric classes of the lower group. -/
def Slice.NoFusion {F : Type u} [Field F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (s : Slice θ M)
    (z w : rationalPoints M) : Prop :=
  let j := rationalPoints.map (s.iso.hom ≫ identityComponentι s.model.Z ≫ s.model.i)
  let e := baseChangeBasePoint (toAlgebraicClosure F) G
  let A := rationalTwist ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ)
  ∀ g ∈ A.centralizer (e s.point), g⁻¹ * e (j z) * g = e (j w) →
    geometricConjugate (Iso.refl M) z w

/-- A unique central translation aligns the lifts. On an invariant open
neighborhood, a connected base stabilizer suffices for comparison of the
entire stable row. In general it suffices to exclude fusion on that row. -/
def TargetRowStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y V : StableSpace F} (s : Slice Y.θ V.H),
    V.θ = Iso.refl V.H →
    ∃ U : Set (rationalPoints V.H), IsOpen U ∧ 1 ∈ U ∧
      (∀ m, ∀ z ∈ U, m⁻¹ * z * m ∈ U) ∧
      ∀ (B : TargetSlice Y V s), (∀ w ∈ B.W, V.E.project w ∈ U) →
      ∀ {G M : GroupScheme (Spec (CommRingCat.of F))}
        [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] {α : G ≅ G} {β : M ≅ M}
        (N : NormData α Y.θ) (L : NormData β V.θ) (p : Regular Y.φ) (q : Regular V.φ),
        N.Strong (Y.E.project p.val) → L.Strong (V.E.project q.val) →
        geometricConjugate Y.θ (Y.E.project p.val) (s.embed (V.E.project q.val)) →
        ∃ c : rationalPoints Y.E.C.toGrp,
          geometricConjugate Y.φ p.val (Y.E.includeCenter c * B.lift q.val) ∧
          (∀ d, geometricConjugate Y.φ p.val (Y.E.includeCenter d * B.lift q.val) → d = c) ∧
          (q.val ∈ B.W →
            (ConnectedSpace s.model.Z.X.left ∨
              ∀ w ∈ B.W, s.NoFusion (V.E.project q.val) (V.E.project w)) →
            (∀ w ∈ B.W, geometricConjugate V.φ q.val w →
              geometricConjugate Y.φ (B.lift q.val) (B.lift w)) →
            (∀ x ∈ (V.S.representatives q).reps, ∀ m, V.S.action.act m x.val ∈ B.W) →
            (∀ x ∈ (V.S.representatives q).reps, ∀ r : Regular Y.φ,
              r.val = Y.E.includeCenter c * B.lift x.val →
              (Y.S.measures r).dh.map Subtype.val =
                (V.S.measures x).dh.map (fun m => B.j m.val)) →
            B.Row p q c)

end Langlands.Endoscopy.Transfer.Descent
