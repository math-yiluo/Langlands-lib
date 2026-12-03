import Langlands.GroupScheme.RelativeIdentityComponent.FieldProductCover
import Langlands.GroupScheme.ComponentPointQuotient

/-! # The difference image of an étale chart around the field identity -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

open Langlands.GroupScheme (rationalPoints)
open Langlands.GroupScheme.RelativeIdentityComponent
open Langlands.GroupScheme.IdentityComponent
open Langlands.GroupScheme.FiniteEtaleImage (liftOver liftOver_fac)

variable {k : Type u} [Field k]
variable (H : Langlands.GroupScheme (Spec (.of k)))

theorem mem_rationalIdentityKernel_iff_mem_identitySet (p : rationalPoints H) :
    p ∈ rationalIdentityKernel H ↔ p.left (IsLocalRing.closedPoint k) ∈ identitySet H := by
  change _root_.ConnectedComponents.mk (p.left (IsLocalRing.closedPoint k)) =
    _root_.ConnectedComponents.mk (identityPoint H) ↔ _
  exact _root_.ConnectedComponents.coe_eq_coe'

/-- The scheme difference of the two projections to a chart. -/
def fieldChartDifference {U : Over (Spec (.of k))} (a : U ⟶ H.X) : U ⊗ U ⟶ H.X :=
  (fst U U ≫ a) / (snd U U ≫ a)

@[reassoc]
theorem comp_fieldChartDifference {U T : Over (Spec (.of k))} (a : U ⟶ H.X)
    (x : T ⟶ U ⊗ U) :
    x ≫ fieldChartDifference H a = (x ≫ fst U U ≫ a) / (x ≫ snd U U ≫ a) := by
  rw [fieldChartDifference, GrpObj.comp_div]

private theorem range_fieldChartDifference_subset [Smooth H.X.hom]
    {U : Over (Spec (.of k))} (a : U ⟶ H.X)
    (ha : Set.range a.left ⊆ identitySet H) :
    Set.range (fieldChartDifference H a).left ⊆ identitySet H := by
  let C := fieldIdentityOver H
  let i := fieldIdentityInclusion H
  let e := fieldIdentityOne H
  have ha' : Set.range a.left ⊆ Set.range i.left := by
    rw [range_fieldIdentityInclusion]
    exact ha
  let a' := liftOver i a ha'
  have he : e ≫ i = η[H.X] := liftOver_fac _ _ _
  have : ConnectedSpace (C ⊗ C).left := by
    change ConnectedSpace (Limits.pullback C.hom C.hom : Scheme.{u})
    infer_instance
  have hc : Set.range (fieldChartDifference H i).left ⊆ identitySet H := by
    apply range_subset_identitySet H _ (lift e e)
    rw [comp_fieldChartDifference, lift_fst_assoc, lift_snd_assoc, he, div_self', Hom.one_def,
      toUnit_unit, Category.id_comp]
  have hcomp : (a' ⊗ₘ a') ≫ fieldChartDifference H i = fieldChartDifference H a := by
    rw [comp_fieldChartDifference, tensorHom_fst_assoc, tensorHom_snd_assoc, liftOver_fac]
    rfl
  rw [← hcomp]
  rintro _ ⟨z, rfl⟩
  exact hc ⟨(a' ⊗ₘ a').left z, rfl⟩

/-- The difference of an étale chart with image in the field identity component and
containing the identity has image exactly that component. -/
theorem range_fieldChartDifference [Smooth H.X.hom]
    {U : Over (Spec (.of k))} (a : U ⟶ H.X) [Etale a.left]
    (ha : Set.range a.left ⊆ identitySet H) (he : identityPoint H ∈ Set.range a.left) :
    Set.range (fieldChartDifference H a).left = identitySet H := by
  refine Set.Subset.antisymm (range_fieldChartDifference_subset H a ha) ?_
  let O : H.X.left.Opens := ⟨Set.range a.left, a.left.isOpenMap.isOpen_range⟩
  let inv : H.X ⟶ H.X := ι[H.X]
  let V : H.X.left.Opens := O ⊓ ⟨inv.left ⁻¹' O, O.isOpen.preimage inv.left.continuous⟩
  let A : Over (Spec (.of k)) := Over.mk (O.ι ≫ H.X.hom)
  let B : Over (Spec (.of k)) := Over.mk (V.ι ≫ H.X.hom)
  let i : A ⟶ H.X := Over.homMk O.ι
  let j : B ⟶ H.X := Over.homMk V.ι
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion O.ι)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
  have hO : Set.range i.left = Set.range a.left := Scheme.Opens.range_ι O
  have hV : Set.range j.left = (V : Set H.X.left) := Scheme.Opens.range_ι V
  have hUnit : identityPoint H ∈ Set.range j.left := by
    rw [hV]
    refine ⟨he, ?_⟩
    change (η[H.X] ≫ inv).left (basePoint k) ∈ Set.range a.left
    rwa [GrpObj.one_inv]
  let b := liftOver i a hO.ge
  have hb : b ≫ i = a := liftOver_fac _ _ _
  have hbs : Surjective b.left := by
    constructor
    intro x
    have hx : i.left x ∈ Set.range a.left := hO ▸ Set.mem_range_self x
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, i.left.isOpenEmbedding.injective (by simpa only [← Scheme.Hom.comp_apply,
      ← Over.comp_left, hb] using hu)⟩
  have hp : Surjective (b ⊗ₘ b).left :=
    MorphismProperty.pullbackMap (P := @Surjective) hbs hbs (Over.w b).symm (Over.w b).symm
  have hj : Set.range j.left ⊆ Set.range i.left := by
    rw [hV, hO]
    exact inf_le_left
  have hjInv : Set.range (j ≫ inv).left ⊆ Set.range i.left := by
    rw [hO]
    rintro _ ⟨x, rfl⟩
    exact x.property.2
  let j₁ := liftOver i j hj
  let j₂ := liftOver i (j ≫ inv) hjInv
  have h₁ : j₁ ≫ i = j := liftOver_fac _ _ _
  have h₂ : j₂ ≫ i = j ≫ inv := liftOver_fac _ _ _
  have hbase : (j₁ ⊗ₘ j₂) ≫ fieldChartDifference H i = fieldOpenProduct H j := by
    rw [comp_fieldChartDifference, tensorHom_fst_assoc, tensorHom_snd_assoc, h₁, h₂,
      ← Category.assoc (snd B B) j inv]
    change (fst B B ≫ j) / (snd B B ≫ j)⁻¹ = _
    rw [div_inv_eq_mul]
    change lift (fst B B ≫ j) (snd B B ≫ j) ≫ μ[H.X] = (j ⊗ₘ j) ≫ μ[H.X]
    congr 1
  have hdiff : (b ⊗ₘ b) ≫ fieldChartDifference H i = fieldChartDifference H a := by
    rw [comp_fieldChartDifference, tensorHom_fst_assoc, tensorHom_snd_assoc, hb]
    rfl
  intro x hx
  obtain ⟨z, hz⟩ := identitySet_subset_range_fieldOpenProduct H j hUnit hx
  obtain ⟨v, hv⟩ := hp.surj ((j₁ ⊗ₘ j₂).left z)
  refine ⟨v, ?_⟩
  rw [← hdiff, Over.comp_left, Scheme.Hom.comp_apply, hv, ← Scheme.Hom.comp_apply,
    ← Over.comp_left, hbase]
  exact hz

end Langlands.AlgebraicGeometry.AlgebraicSpace
