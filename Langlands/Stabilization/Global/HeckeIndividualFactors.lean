import Langlands.Stabilization.Global.HeckeSphericalTensor

/-! # From separate local occurrences to a simultaneous tensor -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Archimedean

namespace Langlands.Stabilization.Global

universe z t

/-- A nonzero bounded intertwiner at each place separately. Its image need
not be fixed under the outside unit subgroup. -/
def TestAction.OccursSeparately {A : Type} [Group A] [TopologicalSpace A]
    {M : HaarData A} {Q : Submodule ℂ (A → ℂ)} (R : TestAction.{z} M Q)
    {S : Type} [DecidableEq S] {H : S → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
    {N : ∀ v, HaarData (H v)} {L : ∀ v, Submodule ℂ (H v → ℂ)}
    (P : ∀ v, TestAction.{t} (N v) (L v)) (i : (∀ v, H v) → A) : Prop :=
  ∀ v, ∃ T : (P v).V →L[ℂ] R.V, T ≠ 0 ∧
    ∀ g x, T ((P v).π g x) = R.π (i (Pi.mulSingle v g)) (T x)

/-- For a given product of place groups, separate occurrence in the global
representation and one nonzero outside fixed vector suffice. -/
def HeckeIndividualFactorsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}
    (B : D.ProductAt τ S)
    {M : HaarData (AdelicGroupPoints F G)} {Q : Submodule ℂ (AdelicGroupPoints F G → ℂ)}
    (R : TestAction.{z} M Q) {H : S → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
    {N : ∀ v, HaarData (H v)} {L : ∀ v, Submodule ℂ (H v → ℂ)}
    (P : ∀ v, TestAction.{t} (N v) (L v))
    (e : (∀ v : S, PlaceGroupPoints F G v.val) ≃* (∀ v, H v)),
    let i := fun h => finiteSetInsertion F G S (e.symm h)
    IsTopologicallyIrreducible R.π → R.PreservesInner →
    (∀ v, IsTopologicallyIrreducible (P v).π) → (∀ v, (P v).PreservesInner) →
    (∃ x : R.V, x ≠ 0 ∧ R.Fixed B.outsideUnits x) → R.OccursSeparately P i →
    R.OccursAt P B.outsideUnits i

end Langlands.Stabilization.Global
