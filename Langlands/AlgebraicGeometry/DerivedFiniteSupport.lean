import Langlands.MathlibBase
import WeilConjectures.Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleClosedPushforward
import WeilConjectures.TraceFormula.OpenCover
import WeilConjectures.TraceFormula.Specialization.SliceSupport

/-!
# Derived complexes supported on disjoint closed subschemes

For a complex vanishing along a quasi-compact map, the adjunction units along a finite disjoint
closed family covering the complement of its image form a product fan.
-/

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.AlgebraicGeometry

local notation "𝒟[" Λ ", " X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

local notation "𝓜[" Λ ", " X "]" =>
  CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private theorem isZero_pullback_disjoint_closedPushforward {W Z X : Scheme.{u}}
    (w : W ⟶ X) (c : Z ⟶ X) [IsClosedImmersion c]
    (h : Disjoint (Set.range w.base) (Set.range c.base)) (B : 𝒟[Λ, Z]) :
    IsZero (L((w)^*⟦Λ⟧).obj (R((c)_*⟦Λ⟧).obj B)) := by
  let V : X.Opens := ⟨(Set.range c.base)ᶜ, c.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hV : Set.range w.base ⊆ Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact fun _ hx hy ↦ Set.disjoint_left.mp h hx hy
  exact isZero_leftDerivedUpperStar_of_range_subset Λ w V.ι hV
    (isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_obj_of_disjoint Λ V.ι c
      (by rw [Scheme.Opens.range_ι]; exact disjoint_compl_left) B)

section Decomposition

variable {X U : Scheme.{u}} (j : U ⟶ X) [QuasiCompact j]
  {I : Type v} [Finite I] {Z : I → Scheme.{u}} (i : ∀ a, Z a ⟶ X)
  [∀ a, IsClosedImmersion (i a)]

private def IsIsoUpperStarMap {W : Scheme.{u}} (g : W ⟶ X)
    {A A' : 𝓜[Λ, X]} (m : A ⟶ A') : Prop :=
  IsIso ((g)^*⟦Λ⟧.map m)

private theorem isIso_upperStar_map_homology {W : Scheme.{u}} (g : W ⟶ X)
    {B B' : 𝒟[Λ, X]} (m : B ⟶ B') (h : IsIso (L((g)^*⟦Λ⟧).map m)) (n : ℤ) :
    IsIsoUpperStarMap Λ g ((DerivedCategory.homologyFunctor _ n).map m) := by
  have : IsIso ((L((g)^*⟦Λ⟧) ⋙ DerivedCategory.homologyFunctor _ n).map m) :=
    (DerivedCategory.homologyFunctor _ n).map_isIso _
  exact (NatIso.isIso_map_iff (leftDerivedUpperStarHomologyIso Λ g n) m).2 this

private theorem isIso_of_pullbackCover
    (hcov : ∀ x, x ∈ Set.range j.base ∨ ∃ a, x ∈ Set.range (i a).base)
    {B B' : 𝒟[Λ, X]} (m : B ⟶ B')
    (h₀ : IsIso (L((j)^*⟦Λ⟧).map m))
    (h₁ : ∀ a, IsIso (L((i a)^*⟦Λ⟧).map m)) : IsIso m := by
  let T : Option I → Scheme.{u} := fun a ↦ Option.rec U Z a
  let g : ∀ a, T a ⟶ X := fun a ↦ Option.rec (motive := fun a ↦ T a ⟶ X) j i a
  have hqc : ∀ a, QuasiCompact (g a) := by
    rintro (_ | a)
    · exact inferInstanceAs (QuasiCompact j)
    · exact inferInstanceAs (QuasiCompact (i a))
  have hcover (x : X) : ∃ a, x ∈ Set.range (g a).base := by
    obtain hx | ⟨a, hx⟩ := hcov x
    · exact ⟨none, hx⟩
    · exact ⟨some a, hx⟩
  rw [DerivedCategory.isIso_iff]
  intro n
  let mₙ := (DerivedCategory.homologyFunctor _ n).map m
  have hm : ∀ a, IsIsoUpperStarMap Λ (g a) mₙ := by
    as_aux_lemma =>
      rintro (_ | a)
      · exact isIso_upperStar_map_homology Λ j m h₀ n
      · exact isIso_upperStar_map_homology Λ (i a) m (h₁ a) n
  have detector := @jointlyReflectIsomorphisms_upperStar_of_cover Λ _ _ X (Option I) _ T g
    hqc hcover
  exact @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ detector _ _ mₙ hm

/-- The projections from a complex to the derived pushforwards of its closed restrictions. -/
def derivedClosedSupportUnitFan (B : 𝒟[Λ, X]) : Fan
    (fun a ↦ R((i a)_*⟦Λ⟧).obj (L((i a)^*⟦Λ⟧).obj B)) :=
  Fan.mk B (fun a ↦ (derivedUpperStarLowerStarAdjunction Λ (i a)).unit.app B)

private theorem isIso_biproductLift_closedSupportUnits
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (i a).base) (Set.range (i b).base))
    (hj : ∀ a, Disjoint (Set.range j.base) (Set.range (i a).base))
    (hcov : ∀ x, x ∈ Set.range j.base ∨ ∃ a, x ∈ Set.range (i a).base)
    (B : 𝒟[Λ, X]) (hB : IsZero (L((j)^*⟦Λ⟧).obj B)) :
    IsIso (biproduct.lift (fun a ↦ (derivedUpperStarLowerStarAdjunction Λ (i a)).unit.app B)) := by
  let F : I → 𝒟[Λ, X] := fun a ↦ R((i a)_*⟦Λ⟧).obj (L((i a)^*⟦Λ⟧).obj B)
  let η : ∀ a, B ⟶ F a := fun a ↦ (derivedUpperStarLowerStarAdjunction Λ (i a)).unit.app B
  refine isIso_of_pullbackCover Λ j i hcov (biproduct.lift η) ?_ ?_
  · have hZ : IsZero (L((j)^*⟦Λ⟧).obj (⨁ F)) :=
      (biproduct.isZero_of_forall_isZero fun b ↦
        isZero_pullback_disjoint_closedPushforward Λ j (i b) (hj b) _).of_iso
        (L((j)^*⟦Λ⟧).mapBiproduct F)
    exact isIso_of_source_target_iso_zero _ hB.isoZero hZ.isoZero
  · intro a
    let G := L((i a)^*⟦Λ⟧)
    have : IsIso (G.map (η a)) :=
      IsIso.of_isIso_fac_right (hh := IsIso.id _)
        ((derivedUpperStarLowerStarAdjunction Λ (i a)).left_triangle_components B)
    have : IsIso (biproduct.lift (fun b ↦ G.map (η b))) :=
      biproduct.isIso_lift_of_isZero _ a (fun b hb ↦
        isZero_pullback_disjoint_closedPushforward Λ (i a) (i b) (hdisj hb.symm) _)
    exact IsIso.of_isIso_fac_right (biproduct.map_lift_mapBiprod G F η)

private def isLimit_fan_of_isIso_biproductLift {C : Type*} [Category C] [HasZeroMorphisms C]
    {F : I → C} [HasBiproduct F] {B : C} (π : ∀ a, B ⟶ F a) (h : IsIso (biproduct.lift π)) :
    IsLimit (Fan.mk B π) :=
  (biproduct.isLimit F).ofIsoLimit
    ((Cone.ext (asIso (biproduct.lift π)) fun ⟨a⟩ ↦ (biproduct.lift_π π a).symm).symm)

/-- If the closed immersions have disjoint ranges covering the complement of `j`, and `B`
vanishes along `j`, the units exhibit `B` as the product of its pushed-forward restrictions. -/
def isLimit_derivedClosedSupportUnitFan
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (i a).base) (Set.range (i b).base))
    (hj : ∀ a, Disjoint (Set.range j.base) (Set.range (i a).base))
    (hcov : ∀ x, x ∈ Set.range j.base ∨ ∃ a, x ∈ Set.range (i a).base)
    (B : 𝒟[Λ, X]) (hB : IsZero (L((j)^*⟦Λ⟧).obj B)) :
    IsLimit (derivedClosedSupportUnitFan Λ i B) := by
  exact isLimit_fan_of_isIso_biproductLift _
    (isIso_biproductLift_closedSupportUnits Λ j i hdisj hj hcov B hB)

end Decomposition

/-- Derived support on a finite disjoint closed family decomposes by the restriction units. -/
def DerivedClosedSupportDecompositionStatement : Prop :=
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ],
  ∀ {X U : Scheme.{u}} (j : U ⟶ X) [QuasiCompact j]
    {I : Type v} [Finite I] {Z : I → Scheme.{u}} (i : ∀ a, Z a ⟶ X)
    [∀ a, IsClosedImmersion (i a)],
    (Pairwise fun a b ↦ Disjoint (Set.range (i a).base) (Set.range (i b).base)) →
    (∀ a, Disjoint (Set.range j.base) (Set.range (i a).base)) →
    (∀ x, x ∈ Set.range j.base ∨ ∃ a, x ∈ Set.range (i a).base) →
    ∀ B : 𝒟[Λ, X], IsZero (L((j)^*⟦Λ⟧).obj B) →
      Nonempty (IsLimit (derivedClosedSupportUnitFan Λ i B))

theorem derivedClosedSupportDecomposition : DerivedClosedSupportDecompositionStatement := by
  intro Λ _ _ X U j _ I _ Z i _ hdisj hj hcov B hB
  exact ⟨isLimit_derivedClosedSupportUnitFan Λ j i hdisj hj hcov B hB⟩

end Langlands.AlgebraicGeometry
