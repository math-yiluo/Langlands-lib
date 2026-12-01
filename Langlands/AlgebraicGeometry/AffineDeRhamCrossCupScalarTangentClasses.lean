import Langlands.AlgebraicGeometry.AffineDeRhamCrossCupScalarTangent
import Langlands.AlgebraicGeometry.AffineCechFunctionCrossPairing
import Langlands.AlgebraicGeometry.AffineDeRhamProductCrossCupH2
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarStructure

/-! # Scalar tangent classes of cross cups of first de Rham classes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Picard.DualNumberThickening

section StructurePull

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  (a : X ⟶ Y) (ha : a ≫ g = f) (α : U.I₀ → V.I₀)
  (hα : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i))

/-- Pullback of degree-one function cocycles along a morphism with compatible charts. -/
def structureCocyclePull : structureCocycles g V →ₗ[R] structureCocycles f U :=
  ((pullFunctions a ha α hα 1).comp (structureCocycles g V).subtype).codRestrict _ (fun z => by
    change cechD U (functions f) 1 (pullFunctions a ha α hα 1 z.val) = 0
    rw [cechD_pullFunctions, show cechD V (functions g) 1 z.val = 0 from z.property, map_zero])

/-- Pullback of degree-one function cohomology along a morphism with compatible charts. -/
def structurePullH1 : structureH1 g V →ₗ[R] structureH1 f U :=
  (structureBoundaries g V).liftQ ((structureBoundaries f U).mkQ.comp
    (structureCocyclePull a ha α hα)) (by
      rintro _ ⟨z, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨pullFunctions a ha α hα 0 z, Subtype.ext ?_⟩
      change cechD U (functions f) 0 (pullFunctions a ha α hα 0 z) =
        pullFunctions a ha α hα 1 (cechD V (functions g) 0 z)
      exact cechD_pullFunctions a ha α hα 0 z)

lemma structurePullH1_class (z : structureCocycles g V) :
    structurePullH1 a ha α hα ((structureBoundaries g V).mkQ z) =
      (structureBoundaries f U).mkQ (structureCocyclePull a ha α hα z) := rfl

end StructurePull

section Residue

variable {R : Type u} [CommRing R] {k : Type u} [Field k] [Algebra R k] {X : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} (U : Scheme.AffineOpenCover.{u} X)
  (U' : Scheme.AffineOpenCover.{u} (scalarScheme πX k)) (γ : U'.I₀ → U.I₀)
  (hγ : ∀ i, coverOpens U' i ≤ (𝟙 (scalarScheme πX k)) ⁻¹ᵁ
    coverOpens (scalarAffineCover πX k U) (γ i))

/-- Reduction of degree-one function classes to a cover of the scalar extension
to the field, through the scalar pullback and the identity with a chart assignment. -/
def residueStructureMap : structureH1 πX U →+ structureH1 (scalarStructure πX k) U' :=
  (structurePullH1 (U := U') (V := scalarAffineCover πX k U) (𝟙 (scalarScheme πX k))
    (Category.id_comp (scalarStructure πX k)) γ hγ).toAddMonoidHom.comp (scalarPullStructureH1 πX k U).toAddMonoidHom

lemma residueStructureMap_smul (r : R) (q : structureH1 πX U) :
    residueStructureMap U U' γ hγ (r • q) = algebraMap R k r • residueStructureMap U U' γ hγ q := by
  change structurePullH1 (U := U') (V := scalarAffineCover πX k U) (𝟙 (scalarScheme πX k))
    (Category.id_comp (scalarStructure πX k)) γ hγ (scalarPullStructureH1 πX k U (r • q)) = _
  rw [(scalarPullStructureH1 πX k U).map_smulₛₗ, LinearMap.map_smul]
  rfl

lemma residueStructureMap_class (z : structureCocycles πX U) :
    residueStructureMap U U' γ hγ ((structureBoundaries πX U).mkQ z) =
      (structureBoundaries (scalarStructure πX k) U').mkQ
        (structureCocyclePull (U := U') (V := scalarAffineCover πX k U)
          (𝟙 (scalarScheme πX k)) (Category.id_comp (scalarStructure πX k)) γ hγ
          (scalarStructureCocycle πX k U z)) := rfl

lemma structureCocyclePull_scalar_val (z : structureCocycles πX U) :
    (structureCocyclePull (U := U') (V := scalarAffineCover πX k U)
      (𝟙 (scalarScheme πX k)) (Category.id_comp (scalarStructure πX k)) γ hγ
      (scalarStructureCocycle πX k U z)).val = reducedFunctionPullback U U' γ hγ z.val := rfl

end Residue

section CrossResidue

variable {R : Type u} [CommRing R] {k : Type u} [Field k] [Algebra R k] {X Y : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (U' : Scheme.AffineOpenCover.{u} (scalarScheme πX k)) (γ : U'.I₀ → U.I₀)
  (hγ : ∀ i, coverOpens U' i ≤ (𝟙 (scalarScheme πX k)) ⁻¹ᵁ
    coverOpens (scalarAffineCover πX k U) (γ i))
  (c : Spec (CommRingCat.of (DualNumber k)) ⟶ Y)
  (hcg : c ≫ πY = dualNumberProjection k ≫ scalarBaseMap (R := R) k)
  (τ₀ : Fin 1 → V.I₀) (hτ₀ : ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) τ₀)

/-- The value at the point of compatible closed forms, as a linear functional. -/
def closedFormPointValue : closedForms πY V →ₗ[R] k where
  toFun ω := pointFormValue V c hcg τ₀ hτ₀ ω.val
  map_add' ω₁ ω₂ := (RelativeForms.epsilonEvaluation (pointSectionMap c hcg hτ₀)).map_add
    (ω₁.val τ₀) (ω₂.val τ₀)
  map_smul' r ω := (RelativeForms.epsilonEvaluation (pointSectionMap c hcg hτ₀)).map_smul r
    (ω.val τ₀)

/-- The function classes paired with values of closed forms at the point,
reduced to the cover of the scalar extension. -/
def crossResidue : structureH1 πX U ⊗[R] closedForms πY V →+
    structureH1 (scalarStructure πX k) U' :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun q => AddMonoidHom.mk' (fun ω =>
        closedFormPointValue V c hcg τ₀ hτ₀ ω • residueStructureMap U U' γ hγ q)
      (fun ω₁ ω₂ => by rw [map_add, add_smul]))
      (fun q₁ q₂ => by ext ω; simp only [AddMonoidHom.mk'_apply, map_add, smul_add,
        AddMonoidHom.add_apply]))
    (fun r q ω => by
      simp only [AddMonoidHom.mk'_apply]
      rw [residueStructureMap_smul, smul_smul, LinearMap.map_smul, Algebra.smul_def, mul_comm])

lemma crossResidue_tmul (q : structureH1 πX U) (ω : closedForms πY V) :
    crossResidue U V U' γ hγ c hcg τ₀ hτ₀ (q ⊗ₜ[R] ω) =
      closedFormPointValue V c hcg τ₀ hτ₀ ω • residueStructureMap U U' γ hγ q :=
  rfl

end CrossResidue

section Claims

variable {R : Type u} [CommRing R] {k : Type u} [Field k] [Algebra R k] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (a : thickening (scalarStructure πX k) ⟶ P)
  (ha : a ≫ πP = projection (scalarStructure πX k) ≫ scalarStructure πX k ≫ scalarBaseMap k)
  (U' : Scheme.AffineOpenCover.{u} (scalarScheme πX k))
  (α : U'.I₀ → (productAffineCover hP U V).I₀)
  (hα : ∀ i, projection (scalarStructure πX k) ⁻¹ᵁ coverOpens U' i ≤
    a ⁻¹ᵁ coverOpens (productAffineCover hP U V) (α i))
  (hb : a ≫ p₁ = projection (scalarStructure πX k) ≫ scalarProjection πX k)
  (c : Spec (CommRingCat.of (DualNumber k)) ⟶ Y)
  (hcg : c ≫ πY = dualNumberProjection k ≫ scalarBaseMap (R := R) k)
  (hc : a ≫ p₂ = structureMap (scalarStructure πX k) ≫ c)
  [Smooth πX] [IsSeparated πX] [Finite U.I₀] [Smooth πY] [IsSeparated πY] [Finite V.I₀]
  [Smooth πP] [IsSeparated πP]

local notation "W" => productAffineCover hP U V

/-- The cocycle of a compatible family of closed forms. -/
def closedFormCocycleOf {Z : Scheme.{u}} {f : Z ⟶ Spec (CommRingCat.of R)}
    {T : Scheme.AffineOpenCover.{u} Z} (ω : closedForms f T) : cocycles f T :=
  ⟨(0, ω.val), by
    have hω := ω.property
    change cechD T (oneForms f) 0 ω.val = 0 ∧ cochainMap T (exteriorD1 f) 0 ω.val = 0 at hω
    change D1 f T (0, ω.val) = 0
    rw [D1_apply, map_zero, map_zero, sub_zero, hω.1, hω.2]
    rfl⟩

omit [Smooth πY] [Finite V.I₀] [IsSeparated πY] in
lemma closedFormClass_eq_mkQ {Z : Scheme.{u}} {f : Z ⟶ Spec (CommRingCat.of R)}
    {T : Scheme.AffineOpenCover.{u} Z} [Smooth f] [IsSeparated f] [Finite T.I₀]
    (ω : closedForms f T) :
    closedFormClass f T ω = (boundaries f T).mkQ (closedFormCocycleOf ω) := rfl

include hb hc in
/-- Cross cups of classes with classes of closed forms on the second factor have
representatives with zero function part whose scalar tangent classes are the
cross residues. -/
theorem exists_positiveCocycle_crossCup_closedForm
    (hpt : ∀ σ : Fin 2 → U'.I₀,
      ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) ((Prod.snd ∘ (α ∘ σ)) ∘ vertex 1))
    (τ₀ : Fin 1 → V.I₀) (hτ₀ : ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) τ₀)
    (γ : U'.I₀ → U.I₀) (hγα : ∀ i, (α i).1 = γ i)
    (hγ : ∀ i, coverOpens U' i ≤ (𝟙 (scalarScheme πX k)) ⁻¹ᵁ
      coverOpens (scalarAffineCover πX k U) (γ i))
    (v : H1 πX U ⊗[R] closedForms πY V) :
    ∃ (z : cocyclesTwo πP (W)) (hz : z.val.1 = 0),
      (boundariesTwo πP (W)).mkQ z =
        crossCupH1 hπ hP U V ((closedFormClass πY V).lTensor (H1 πX U) v) ∧
      (structureBoundaries (scalarStructure πX k) U').mkQ
          (scalarTangentOverlapCocycle a ha U' (W) α hα z hz) =
        crossResidue U V U' γ hγ c hcg τ₀ hτ₀
          ((toStructureH1 πX U).rTensor (closedForms πY V) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x ω =>
    obtain ⟨x', rfl⟩ := (boundaries πX U).mkQ_surjective x
    let la := LocalPullbacks.ofMorphism (U := W) (V := U) (⊥ : Ideal R) p₁ hπ Prod.fst
      (productAffineCover_le_fstPreimage hP U V)
    let lb := LocalPullbacks.ofMorphism (U := W) (V := V) (⊥ : Ideal R) p₂ (hP.w.symm.trans hπ)
      Prod.snd (productAffineCover_le_sndPreimage hP U V)
    let y : cocycles πY V := closedFormCocycleOf ω
    let z : cocyclesTwo πP (W) := ⟨_, cupOneCochain_mem_cocyclesTwo πP (W)
      (la.cocyclePullback (Ideal.bot_mul _) x') (lb.cocyclePullback (Ideal.bot_mul _) y)⟩
    have hval : z.val = cupOneCochain πP (W) (productFstC1 hπ hP U V x'.val)
        (productSndC1 hπ hP U V (0, ω.val)) := by
      change cupOneCochain πP (W) (la.cochainOne (Ideal.bot_mul _) x'.val)
        (lb.cochainOne (Ideal.bot_mul _) y.val) = _
      rw [cochainOne_ofMorphism (U := W) (V := U) p₁ hπ Prod.fst
          (productAffineCover_le_fstPreimage hP U V) x'.val,
        cochainOne_ofMorphism (U := W) (V := V) p₂ (hP.w.symm.trans hπ) Prod.snd
          (productAffineCover_le_sndPreimage hP U V) y.val]
      rfl
    have hz : z.val.1 = 0 := by
      rw [hval]
      exact crossCochain_zero_right hπ hP U V x'.val.1
    refine ⟨z, hz, ?_, ?_⟩
    · rw [LinearMap.lTensor_tmul, crossCupH1_tmul, closedFormClass_eq_mkQ]
      exact (cupH1ToH2_class πP (W) (la.cocyclePullback (Ideal.bot_mul _) x')
        (lb.cocyclePullback (Ideal.bot_mul _) y)).symm
    · let s := structureCocyclePull (U := U') (V := scalarAffineCover πX k U)
        (𝟙 (scalarScheme πX k)) (Category.id_comp (scalarStructure πX k)) γ hγ
        (scalarStructureCocycle πX k U (forgetFormsCocycle πX U x'))
      have hζ : scalarTangentOverlapCocycle a ha U' (W) α hα z hz =
          closedFormPointValue V c hcg τ₀ hτ₀ ω • s := by
        apply Subtype.ext
        change scalarTangentCochainEvaluation a ha U' (W) α hα 1 z.val.2.1 =
          closedFormPointValue V c hcg τ₀ hτ₀ ω • reducedFunctionPullback U U' γ hγ x'.val.1
        rw [hval]
        exact scalarTangentCochainEvaluation_cupOne_closedForm hπ hP U V a ha U' α hα hb c hcg hc
          x' ω hpt τ₀ hτ₀ γ hγα hγ
      rw [hζ, map_smul, LinearMap.rTensor_tmul, crossResidue_tmul, toStructureH1_class,
        residueStructureMap_class]
  | add v₁ v₂ h₁ h₂ =>
    obtain ⟨z₁, hz₁, e₁, f₁⟩ := h₁
    obtain ⟨z₂, hz₂, e₂, f₂⟩ := h₂
    have hz : (z₁ + z₂).val.1 = 0 := by
      change z₁.val.1 + z₂.val.1 = 0
      rw [hz₁, hz₂, add_zero]
    refine ⟨z₁ + z₂, hz, by rw [map_add, e₁, e₂, map_add, map_add], ?_⟩
    have hadd : scalarTangentOverlapCocycle a ha U' (W) α hα (z₁ + z₂) hz =
        scalarTangentOverlapCocycle a ha U' (W) α hα z₁ hz₁ +
          scalarTangentOverlapCocycle a ha U' (W) α hα z₂ hz₂ :=
      Subtype.ext ((scalarTangentCochainEvaluation a ha U' (W) α hα 1).map_add _ _)
    rw [hadd, map_add, f₁, f₂, map_add, map_add]

include hb in
/-- Cross cups of classes of closed forms on the first factor with classes on
the second have representatives with zero function part and vanishing scalar
tangent class. -/
theorem exists_positiveCocycle_crossCup_closedForm_fst (u : closedForms πX U ⊗[R] H1 πY V) :
    ∃ (z : cocyclesTwo πP (W)) (hz : z.val.1 = 0),
      (boundariesTwo πP (W)).mkQ z =
        crossCupH1 hπ hP U V ((closedFormClass πX U).rTensor (H1 πY V) u) ∧
      (structureBoundaries (scalarStructure πX k) U').mkQ
          (scalarTangentOverlapCocycle a ha U' (W) α hα z hz) = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul f y =>
    obtain ⟨y', rfl⟩ := (boundaries πY V).mkQ_surjective y
    let la := LocalPullbacks.ofMorphism (U := W) (V := U) (⊥ : Ideal R) p₁ hπ Prod.fst
      (productAffineCover_le_fstPreimage hP U V)
    let lb := LocalPullbacks.ofMorphism (U := W) (V := V) (⊥ : Ideal R) p₂ (hP.w.symm.trans hπ)
      Prod.snd (productAffineCover_le_sndPreimage hP U V)
    let x : cocycles πX U := closedFormCocycleOf f
    let z : cocyclesTwo πP (W) := ⟨_, cupOneCochain_mem_cocyclesTwo πP (W)
      (la.cocyclePullback (Ideal.bot_mul _) x) (lb.cocyclePullback (Ideal.bot_mul _) y')⟩
    have hval : z.val = cupOneCochain πP (W) (productFstC1 hπ hP U V (0, f.val))
        (productSndC1 hπ hP U V y'.val) := by
      change cupOneCochain πP (W) (la.cochainOne (Ideal.bot_mul _) x.val)
        (lb.cochainOne (Ideal.bot_mul _) y'.val) = _
      rw [cochainOne_ofMorphism (U := W) (V := U) p₁ hπ Prod.fst
          (productAffineCover_le_fstPreimage hP U V) x.val,
        cochainOne_ofMorphism (U := W) (V := V) p₂ (hP.w.symm.trans hπ) Prod.snd
          (productAffineCover_le_sndPreimage hP U V) y'.val]
      rfl
    have hz : z.val.1 = 0 := by
      rw [hval]
      exact crossCochain_zero_left hπ hP U V y'.val.1
    refine ⟨z, hz, ?_, ?_⟩
    · rw [LinearMap.rTensor_tmul, crossCupH1_tmul, closedFormClass_eq_mkQ]
      exact (cupH1ToH2_class πP (W) (la.cocyclePullback (Ideal.bot_mul _) x)
        (lb.cocyclePullback (Ideal.bot_mul _) y')).symm
    · have hζ : scalarTangentOverlapCocycle a ha U' (W) α hα z hz = 0 := by
        apply Subtype.ext
        change scalarTangentCochainEvaluation a ha U' (W) α hα 1 z.val.2.1 = 0
        rw [hval]
        exact scalarTangentCochainEvaluation_cupOne_closedForm_fst hπ hP U V a ha U' α hα hb f y'
      rw [hζ, map_zero]
  | add u₁ u₂ h₁ h₂ =>
    obtain ⟨z₁, hz₁, e₁, f₁⟩ := h₁
    obtain ⟨z₂, hz₂, e₂, f₂⟩ := h₂
    have hz : (z₁ + z₂).val.1 = 0 := by
      change z₁.val.1 + z₂.val.1 = 0
      rw [hz₁, hz₂, add_zero]
    refine ⟨z₁ + z₂, hz, by rw [map_add, e₁, e₂, map_add, map_add], ?_⟩
    have hadd : scalarTangentOverlapCocycle a ha U' (W) α hα (z₁ + z₂) hz =
        scalarTangentOverlapCocycle a ha U' (W) α hα z₁ hz₁ +
          scalarTangentOverlapCocycle a ha U' (W) α hα z₂ hz₂ :=
      Subtype.ext ((scalarTangentCochainEvaluation a ha U' (W) α hα 1).map_add _ _)
    rw [hadd, map_add, f₁, f₂, add_zero]

end Claims

end Langlands.AlgebraicGeometry.AffineCechDeRham
