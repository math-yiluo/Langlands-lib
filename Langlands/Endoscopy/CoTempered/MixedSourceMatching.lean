import Langlands.Endoscopy.CoTempered.MixedPrincipalImage
import Langlands.Endoscopy.SimultaneousTransfer.ForwardDescent

/-! # Local partners for the principal matching datum -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PrincipalCuts PrincipalCuts.Rational
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
universe u v z
set_option maxHeartbeats 2400000

namespace MixedSourceMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- Group geometric conjugates and identify each retained row with its
translate. This leaves the coefficients outside the retained rows subject
to geometric conjugacy alone unless linked to a retained class. -/
def related {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y)
    (τ : Equiv.Perm (A.N.rows Y.E)) (i j : Y.tests.Index) : Prop :=
  geometricConjugate Y.φ (show Regular Y.φ from i).val (show Regular Y.φ from j).val ∨
    ∃ p : A.N.rows Y.E, i = (τ p).val ∧ j = p.val

/-- On a neighborhood, first descend from the stable side to the source.
The composite back to the stable side has the original coefficients
after summation in the quotient by the indicated relations. -/
def Reverse {X : SourceSpace F} {Y : StableSpace F} {A : LocalMatching X Y}
    {T : Type z} [TopologicalSpace T] (C : A.Parameters T) (τ : Equiv.Perm (A.N.rows Y.E)) : Prop :=
  ∀ t : T, ∃ U : Set T, t ∈ U ∧ IsOpen U ∧
    ∃ D : Matching.SumData.{u,u,v} Y.tests X.tests, D.Descent ∧
    ∀ p : A.N.rows Y.E, C.value p ∈ U →
      ∃ q : (D.rows.composite A.rows).regular, q.val = p.val ∧
        Finsupp.mapDomain (Quot.mk (related A τ)) ((D.rows.composite A.rows).coeff q) =
          Finsupp.single (Quot.mk (related A τ) p.val) 1

variable {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)}

/-- Retain the measures, factors and representatives of the two packet charts. -/
def localData (M : MatchingData N P S) (coh : S.Coherent) (cen : S.CentralMeasures)
    (tor : S.TorusMeasures) :
    LocalMatching (F := F) { G, α, D := P, d := M.sourceConverges }
      { H, J := H, θ := Iso.refl H, φ := Iso.refl H, E, S, s := M.targetConverges,
        coherent := coh, central := cen, tori := tor } :=
  ⟨N, M.factors, M.compatible, M.reps⟩

end MixedSourceMatching
open MixedSourceMatching

/-- Reverse descent on invariant stable values and regular or singular
covers on marked rows give the local partners on the image. -/
def MixedSourceMatchingStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : MatchingData N P S)
    (coh : S.Coherent) (cen : S.CentralMeasures) (tor : S.TorusMeasures)
    (τ : Equiv.Perm (N.rows E)) (marked : Prop) {T : Type z} [TopologicalSpace T] [ZeroDimensionalSpace T]
    (C : (localData M coh cen tor).Parameters T),
    Reverse.{u,v,z} C τ → (marked → C.Covered.{u,v,z}) →
      MixedPrincipalImage.GermsOnImage.{u,z} M τ marked

#check MixedSourceMatchingStatement
end Langlands.Endoscopy.CoTempered
