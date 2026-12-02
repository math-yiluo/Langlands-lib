import Langlands.Geometry.Building.Admissible.ScalarExtension
import Langlands.Geometry.Building.EnlargedSplitTorusTranslation
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction

/-! # The translation direction through the extended centralizer torus -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} (t : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap k ℓ
local notation "Gℓ" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "Sℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "iℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i
local notation "tℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) t

private instance : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance : LocallyOfFiniteType (Gℓ).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom b)
  infer_instance

/-- The largest split part of the pulled-back centralizer, with its factorization
of the pulled-back source torus and its maximality in the ambient group. -/
structure QuasiSplitExtensionTorus where
  splitPart : CommGroupScheme (Spec (CommRingCat.of ℓ))
  inclusion : splitPart ⟶ Tℓ
  isLargest : IsLargestSplitSubtorus (CommGroupScheme.groupHom inclusion)
  fromBase : Sℓ ⟶ splitPart
  factorization : CommGroupScheme.groupHom fromBase ≫ CommGroupScheme.groupHom inclusion ≫ tℓ = iℓ
  isMaximal : IsMaximalSplitTorus (CommGroupScheme.groupHom inclusion ≫ tℓ)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem largestSplitPart_isMaximal
    {A : CommGroupScheme (Spec (CommRingCat.of ℓ))} (a : A.toGrp ⟶ (Tℓ).toGrp)
    (ha : IsLargestSplitSubtorus a) (ht : IsClosedSubgroup tℓ)
    (hc : (torusCentralizer (T := Sℓ) iℓ).IsRepresentedBy tℓ)
    (f : (Sℓ).toGrp ⟶ A.toGrp) (hfac : f ≫ a ≫ tℓ = iℓ) :
    IsMaximalSplitTorus (a ≫ tℓ) := by
  refine ⟨IsSplitSubtorus.comp ha.1 ht, ?_⟩
  intro U j hj g hg
  have hcontain : SubgroupFunctor.range j ≤ torusCentralizer (T := Sℓ) iℓ :=
    (range_le_torusCentralizer j).trans (torusCentralizer_le_of_factor (B := Sℓ) j iℓ (f ≫ g) (by
      rw [Category.assoc, hg, hfac]))
  let jT := hc.factorHom j hcontain
  have hjT : jT ≫ tℓ = j := hc.factorHom_comp j hcontain
  have hjclosed : IsClosedSubgroup jT := IsClosedSubgroup.of_comp ht (by rw [hjT]; exact hj.2)
  have hjg : g ≫ jT = a := by
    have h : (g ≫ jT) ≫ tℓ = a ≫ tℓ := by rw [Category.assoc, hjT, hg]
    apply Grp.hom_ext
    exact hc.1.right_cancellation _ _
      (by simpa only [Grp.comp_hom_hom] using congrArg (fun q => q.hom.hom) h)
  exact ha.isMaximalSplitTorus.2 U jT ⟨hj.1, hjclosed⟩ g hjg

/-- Construct the largest split part of `T_ℓ`, where `T` represents the centralizer
of the given split torus. Any split torus containing the result centralizes the
pulled-back source torus and therefore lies in `T_ℓ`. -/
def quasiSplitExtensionTorus (hi : IsSplitSubtorus i) (ht : IsClosedSubgroup t)
    (hc : (torusCentralizer i).IsRepresentedBy t) :
    QuasiSplitExtensionTorus (ℓ := ℓ) (i := i) t := by
  have htℓ : IsClosedSubgroup tℓ := ht.baseChange b
  letI : IsAffine (Gℓ).X.left := isAffine_of_isAffineHom (Gℓ).X.hom
  let H := exists_largestSplitSubtorus_of_isClosedSubgroup Gℓ Tℓ tℓ htℓ
  let A := H.choose
  let a := H.choose_spec.choose
  have ha : IsLargestSplitSubtorus a := H.choose_spec.choose_spec
  have hcℓ : (torusCentralizer (T := Sℓ) iℓ).IsRepresentedBy tℓ := by
    rw [torusCentralizer_baseChange]
    exact hc.baseChange b
  let s := torusCentralizerFactor (B := Sℓ) iℓ hcℓ
  have hSℓ : IsSplitTorus (Sℓ).toGrp := hi.1.baseChange b
  have hf' : ∃ f : (Sℓ).toGrp ⟶ A.toGrp, f ≫ a = s := (ha.2 Sℓ s hSℓ).exists
  let f := hf'.choose
  have hf : f ≫ a = s := hf'.choose_spec
  have hfac : f ≫ a ≫ tℓ = iℓ := by
    rw [← Category.assoc, hf, torusCentralizerFactor_comp (B := Sℓ)]
  exact ⟨A, Additive.ofMul a, ha, Additive.ofMul f, hfac,
    largestSplitPart_isMaximal t a ha htℓ hcℓ f hfac⟩

namespace QuasiSplitExtensionTorus

variable {t} (A : QuasiSplitExtensionTorus (ℓ := ℓ) (i := i) t)

/-- The largest split part embedded in the ambient pulled-back group. -/
abbrev ambientInclusion : A.splitPart.toGrp ⟶ Gℓ := CommGroupScheme.groupHom A.inclusion ≫ tℓ

/-- Base change on the source split torus followed by inclusion into the largest
split part of the centralizer torus over the extension. -/
def direction (hS : IsSplitTorus S.toGrp) : V S →ₗ[ℝ] V A.splitPart :=
  (cocharacterMapReal A.fromBase).comp (splitCocharacterBaseChange (K := ℓ) S hS).toLinearMap

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Composing with the inclusion into `T_ℓ` gives `scalarExtensionDirection`, the base
change of the cocharacter map of `S → T`. -/
theorem direction_factor (hS : IsSplitTorus S.toGrp) (s : S ⟶ T)
    (hs : CommGroupScheme.groupHom s ≫ t = i) (ht : IsClosedSubgroup t) :
    (cocharacterMapReal A.inclusion).comp (A.direction hS) =
      scalarExtensionDirection ℓ s := by
  let : IsClosedImmersion (tℓ).hom.hom.left := ht.baseChange b
  have hf : A.fromBase ≫ A.inclusion = (CommGroupScheme.baseChange b).map s := by
    have he : CommGroupScheme.groupHom (A.fromBase ≫ A.inclusion) ≫ tℓ =
        CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map s) ≫ tℓ := by
      change (CommGroupScheme.groupHom A.fromBase ≫ CommGroupScheme.groupHom A.inclusion) ≫ tℓ =
        (GroupScheme.baseChange b).map (CommGroupScheme.groupHom s) ≫ tℓ
      rw [Category.assoc, A.factorization, ← Functor.map_comp, hs]
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply (cancel_mono (tℓ).hom.hom.left).mp
    exact congrArg (fun q => q.hom.hom.left) he
  apply TensorProduct.AlgebraTensorModule.ext
  intro r ν
  change cocharacterMapReal A.inclusion
      (cocharacterMapReal A.fromBase (splitCocharacterBaseChange (K := ℓ) S hS (r ⊗ₜ[ℤ] ν))) = _
  simp only [scalarExtensionDirection, LinearMap.comp_apply, splitCocharacterBaseChange_tmul,
    cocharacterMapReal_tmul,
    LinearMap.baseChange_tmul]
  change r ⊗ₜ[ℤ] ((cocharacterLattice.baseChange b S ν ≫ A.fromBase) ≫ A.inclusion) =
    r ⊗ₜ[ℤ] cocharacterLattice.baseChange b T (ν ≫ s)
  rw [Category.assoc, hf, cocharacterLattice.baseChange_comp]

/-- The unscaled reduced direction is the composite of split-torus base change
and the reduced cocharacter inclusion. -/
def reducedDirection (hS : IsSplitTorus S.toGrp) :
    TranslationSpace i →ₗ[ℝ] TranslationSpace A.ambientInclusion :=
  (splitTorusTranslationMap (hS.baseChange b) A.isLargest.1.1 A.fromBase
    iℓ A.ambientInclusion A.factorization).comp
      (splitTranslationBaseChange (K := ℓ) hS i).toLinearMap

/-- On representatives, the reduced direction is the quotient of `direction`. -/
@[simp] theorem reducedDirection_mk (hS : IsSplitTorus S.toGrp) (w : V S) :
    A.reducedDirection hS ((rootAnnihilator i).mkQ w) =
      (rootAnnihilator A.ambientInclusion).mkQ (A.direction hS w) := rfl

/-- The reduced direction is injective by reflection of the root annihilator. -/
theorem reducedDirection_injective (hS : IsSplitTorus S.toGrp) :
    Function.Injective (A.reducedDirection hS) :=
  (splitTorusTranslationMap_injective (hS.baseChange b) A.isLargest.1.1 A.fromBase
    iℓ A.ambientInclusion A.factorization).comp
      (splitTranslationBaseChange (K := ℓ) hS i).injective

end QuasiSplitExtensionTorus
end Langlands.Geometry.Building
