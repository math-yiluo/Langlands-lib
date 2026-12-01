import Langlands.AlgebraicGeometry.AffineDeRhamProductCrossCup
import Langlands.AlgebraicGeometry.AffineDeRhamProductKunnethComparison
import Langlands.AlgebraicGeometry.AffineCechDeRhamCupH2
import Langlands.AlgebraicGeometry.AffineCechDeRhamSchemePullback
import Langlands.Cohomology.ModuleComplex.LowDegreeTensorKunneth

/-! # The geometric cross cup in the degree-two product comparison -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HomologicalComplex
open Langlands.Cohomology Langlands.Cohomology.ModuleComplex
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option maxRecDepth 1024

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

section OrdinaryCochains

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  (a : X ⟶ Y) (ha : a ≫ g = f) (α : U.I₀ → V.I₀)
  (hα : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i))

/-- In the local-lift pullback of a global morphism, the correction vanishes
and both coordinates are ordinary pullbacks. -/
lemma cochainOne_ofMorphism (x : C1 g V) :
    (LocalPullbacks.ofMorphism (⊥ : Ideal R) a ha α hα).cochainOne (Ideal.bot_mul _) x =
      (pullFunctions a ha α hα 1 x.1, pullOneForms a ha α hα 0 x.2) := by
  apply Prod.ext
  · funext τ
    rw [LocalPullbacks.cochainOne_fst]
    let L := LocalPullbacks.ofMorphism (⊥ : Ideal R) a ha α hα
    let r := L.sections τ 0
    change r (x.1 (α ∘ τ)) + RelativeForms.contractDifferenceOne r r (Ideal.bot_mul _)
      (L.congruent τ 1 0) _ = r (x.1 (α ∘ τ))
    rw [RelativeForms.contractDifferenceOne_self, add_zero]
  · rfl

end OrdinaryCochains

section Generic

variable {R : Type u} [CommRing R] {A B : CochainComplex (ModuleCat.{u} R) ℕ}

/-- The cycle map of a morphism of module complexes is the morphism on
the underlying cochains. -/
private lemma iCycles_cyclesMap_apply (φ : A ⟶ B) (i : ℕ) (w : A.cycles i) :
    B.iCycles i (cyclesMap φ i w) = φ.f i (A.iCycles i w) :=
  ConcreteCategory.congr_hom (cyclesMap_i φ i) w

end Generic

section Product

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀]

local notation "K" => exteriorCechTotal πX U
local notation "L" => exteriorCechTotal πY V
local notation "T" => tensorCochain K L
local notation "T₀" => tensorOfTotals (exteriorCechBicomplex πX U) (exteriorCechBicomplex πY V)
local notation "W" => productAffineCover hP U V
local notation "C" => exteriorCechTotal πP (W)
local notation "comparison" => biCechExteriorToAffineProduct hP U V πP
set_option quotPrecheck false in
local notation "A₀" => HomologicalComplex₂.total
  (biCechExteriorBicomplex (coverPreimages p₁ U) (coverPreimages p₂ V) πP) up

omit [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀] in
private lemma tensorDegreeOneCycles_i_explicit (x : cocycles πX U) (y : cocycles πY V) :
    (T₀).iCycles 2 (tensorDegreeOneCycles K L
      ((exteriorCechTotalCyclesOneIso πX U).inv x ⊗ₜ[R]
        (exteriorCechTotalCyclesOneIso πY V).inv y)) =
      tensorDegreeOneCochain U V x.val y.val := by
  let x' := (exteriorCechTotalCyclesOneIso πX U).inv x
  let y' := (exteriorCechTotalCyclesOneIso πY V).inv y
  let i := ιMapBifunctor K L (curriedTensor (ModuleCat.{u} R)) up 1 1 2 rfl
  have h := ConcreteCategory.congr_hom (tensorDegreeOneCycles_i K L) (x' ⊗ₜ[R] y')
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at h
  have hx := iCycles_exteriorCechTotalCyclesOneIso_inv πX U x
  have hy := iCycles_exteriorCechTotalCyclesOneIso_inv πY V y
  exact h.trans (congrArg i (congrArg₂ (fun u v => u ⊗ₜ[R] v) hx hy))

/-- The regrouping isomorphism on degree-two cycles is the regrouping
equivalence on the underlying cochains. -/
lemma productTensorCycles_iso_value (z : (T₀).cycles 2) :
    (A₀).iCycles 2 ((productTensorTotalCyclesTwoIso hπ hP U V).hom z) =
      productTensorCochainEquiv hπ hP U V 2 ((T₀).iCycles 2 z) :=
  ConcreteCategory.congr_hom (productTensorTotalCyclesTwoIso_iCycles hπ hP U V) z

/-- The regrouping isomorphism in degree two on the class of a cycle. -/
lemma productTensorTotalH2Iso_homologyπ_apply (z : (T₀).cycles 2) :
    (productTensorTotalH2Iso hπ hP U V).hom ((T₀).homologyπ 2 z) =
      (A₀).homologyπ 2 ((productTensorTotalCyclesTwoIso hπ hP U V).hom z) := by
  have h := ConcreteCategory.congr_hom (productTensorTotalH2Iso_homologyπ hπ hP U V) z
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h

/-- The explicit cochain comparison is the product comparison followed by
the passage to explicit degree-two coordinates. -/
private lemma productTensorToOrdinary_apply (x : (T₀).X 2) :
    (exteriorTwoShortComplexIso πP (W)).hom.τ₂ (productTensorToAffineCover hπ hP U V 2 x) =
      productTensorToOrdinary hπ hP U V x :=
  rfl

variable [Smooth πX] [Smooth πY] [Smooth πP] [IsSeparated πP]
  (hAW : Bicosimplicial.AlexanderWhitneyLowDegreeQuasiIsoStatement.{u, u})

omit [Smooth πX] [Smooth πY] in
/-- The product isomorphism is regrouping, then the map induced by the
product comparison, then the explicit degree-two quotient. -/
lemma productTensorH2Iso_hom :
    (productTensorH2Iso hπ hP U V hAW).hom =
      (productTensorTotalH2Iso hπ hP U V).hom ≫ homologyMap (comparison) 2 ≫
        (exteriorCechTotalH2Iso πP (W)).hom := by
  simp only [productTensorH2Iso, biCechExteriorProductH2Iso, Iso.trans_hom, isoOfQuasiIsoAt_hom]

omit [IsSeparated πX] [IsSeparated πY] [Smooth πX] [Smooth πY] in
/-- The class of a cycle under a composite degree-two comparison ending in
the explicit cocycle quotient, computed from the cochain maps. The morphism
of complexes is a variable, so that no identity here depends on its
construction. -/
private lemma homology_value_of_cochains {A S : CochainComplex (ModuleCat.{u} R) ℕ}
    (φ : A ⟶ C) (Φ : S.homology 2 ⟶ ModuleCat.of R (H2 πP (W)))
    (E : S.homology 2 ⟶ A.homology 2)
    (hΦ : Φ = E ≫ homologyMap φ 2 ≫ (exteriorCechTotalH2Iso πP (W)).hom)
    (z : S.cycles 2) (w : A.cycles 2) (hE : E (S.homologyπ 2 z) = A.homologyπ 2 w)
    (a : A.X 2) (h₁ : A.iCycles 2 w = a) (c : (C).X 2) (h₂ : c = φ.f 2 a)
    (k : cocyclesTwo πP (W)) (hk : (exteriorTwoShortComplexIso πP (W)).hom.τ₂ c = k.val) :
    Φ (S.homologyπ 2 z) = (boundariesTwo πP (W)).mkQ k := by
  have hn := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ 2) w
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  rw [hΦ, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hE, hn,
    exteriorCechTotalH2Iso_homologyπ]
  apply congrArg
  apply Subtype.ext
  rw [exteriorCechTotalCyclesTwoIso_hom_val, iCycles_cyclesMap_apply, h₁, ← h₂]
  exact hk

omit [Smooth πX] [Smooth πY] in
/-- The product-cover isomorphism on the class of a cycle whose cochain
has known explicit coordinates. -/
private lemma productTensorH2Iso_homologyπ (z : (T₀).cycles 2) (k : cocyclesTwo πP (W))
    (hk : productTensorToOrdinary hπ hP U V ((T₀).iCycles 2 z) = k.val) :
    (productTensorH2Iso hπ hP U V hAW).hom ((T₀).homologyπ 2 z) = (boundariesTwo πP (W)).mkQ k :=
  homology_value_of_cochains hP U V (comparison) (productTensorH2Iso hπ hP U V hAW).hom
    (productTensorTotalH2Iso hπ hP U V).hom (productTensorH2Iso_hom hπ hP U V hAW) z
    ((productTensorTotalCyclesTwoIso hπ hP U V).hom z)
    (productTensorTotalH2Iso_homologyπ_apply hπ hP U V z)
    (productTensorCochainEquiv hπ hP U V 2 ((T₀).iCycles 2 z))
    (productTensorCycles_iso_value hπ hP U V z)
    (productTensorToAffineCover hπ hP U V 2 ((T₀).iCycles 2 z))
    (productTensorToAffineCover_apply hπ hP U V 2 ((T₀).iCycles 2 z)) k
    ((productTensorToOrdinary_apply hπ hP U V ((T₀).iCycles 2 z)).trans hk)

/-- The product-cover isomorphism reads the degree-two class of the included
tensor of actual one-cocycles as their geometric cross cup. -/
theorem productTensorH2Iso_tensorDegreeOneCycles (x : cocycles πX U) (y : cocycles πY V) :
    (productTensorH2Iso hπ hP U V hAW).hom ((T₀).homologyπ 2 (tensorDegreeOneCycles K L
      ((exteriorCechTotalCyclesOneIso πX U).inv x ⊗ₜ[R]
        (exteriorCechTotalCyclesOneIso πY V).inv y))) =
    cupH1ToH2 πP (W)
      (schemePullbackH1 (U := W) (V := U) p₁ hπ Prod.fst
        (productAffineCover_le_fstPreimage hP U V) ((boundaries πX U).mkQ x))
      (schemePullbackH1 (U := W) (V := V) p₂ (hP.w.symm.trans hπ) Prod.snd
        (productAffineCover_le_sndPreimage hP U V) ((boundaries πY V).mkQ y)) := by
  let a := LocalPullbacks.ofMorphism (U := W) (V := U) (⊥ : Ideal R) p₁ hπ Prod.fst
    (productAffineCover_le_fstPreimage hP U V)
  let b := LocalPullbacks.ofMorphism (U := W) (V := V) (⊥ : Ideal R) p₂ (hP.w.symm.trans hπ)
    Prod.snd (productAffineCover_le_sndPreimage hP U V)
  have hcup := productTensorToOrdinary_tensorDegreeOneCochain hπ hP U V x.val y.val
  have ha := cochainOne_ofMorphism (U := W) (V := U) p₁ hπ Prod.fst
    (productAffineCover_le_fstPreimage hP U V) x.val
  have hb := cochainOne_ofMorphism (U := W) (V := V) p₂ (hP.w.symm.trans hπ) Prod.snd
    (productAffineCover_le_sndPreimage hP U V) y.val
  have hclass := cupH1ToH2_class πP (W) (a.cocyclePullback (Ideal.bot_mul _) x)
    (b.cocyclePullback (Ideal.bot_mul _) y)
  refine (productTensorH2Iso_homologyπ hπ hP U V hAW _ _ ?_).trans hclass.symm
  exact (congrArg (productTensorToOrdinary hπ hP U V)
    (tensorDegreeOneCycles_i_explicit U V x y)).trans
      (hcup.trans (congrArg₂ (cupOneCochain πP (W)) ha.symm hb.symm))

/-- The cross cup product of first de Rham classes of the two factors,
computed on the product cover. -/
def crossCupH1 : H1 πX U ⊗[R] H1 πY V →ₗ[R] H2 πP (W) :=
  TensorProduct.lift ((cupH1ToH2 πP (W)).compl₁₂
    (schemePullbackH1 (U := W) (V := U) p₁ hπ Prod.fst (productAffineCover_le_fstPreimage hP U V))
    (schemePullbackH1 (U := W) (V := V) p₂ (hP.w.symm.trans hπ) Prod.snd
      (productAffineCover_le_sndPreimage hP U V)))

lemma crossCupH1_tmul (x : H1 πX U) (y : H1 πY V) :
    crossCupH1 hπ hP U V (x ⊗ₜ[R] y) =
      cupH1ToH2 πP (W)
        (schemePullbackH1 (U := W) (V := U) p₁ hπ Prod.fst
          (productAffineCover_le_fstPreimage hP U V) x)
        (schemePullbackH1 (U := W) (V := V) p₂ (hP.w.symm.trans hπ) Prod.snd
          (productAffineCover_le_sndPreimage hP U V) y) := by
  rw [crossCupH1, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply]

/-- The product-cover isomorphism sends the class of the included tensor of
two one-cocycles to the cross cup product of their classes. -/
theorem productTensorH2Iso_tensorDegreeOneCycles_crossCup (x : cocycles πX U)
    (y : cocycles πY V) :
    (productTensorH2Iso hπ hP U V hAW).hom ((T₀).homologyπ 2 (tensorDegreeOneCycles K L
      ((exteriorCechTotalCyclesOneIso πX U).inv x ⊗ₜ[R]
        (exteriorCechTotalCyclesOneIso πY V).inv y))) =
    crossCupH1 hπ hP U V ((boundaries πX U).mkQ x ⊗ₜ[R] (boundaries πY V).mkQ y) :=
  (productTensorH2Iso_tensorDegreeOneCycles hπ hP U V hAW x y).trans
    (crossCupH1_tmul hπ hP U V _ _).symm

end Product

end Langlands.AlgebraicGeometry.AffineCechDeRham
