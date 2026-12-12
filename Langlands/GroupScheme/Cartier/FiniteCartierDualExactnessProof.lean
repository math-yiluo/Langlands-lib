import Langlands.GroupScheme.Cartier.FiniteAffineExactness
import Langlands.GroupScheme.Cartier.FiniteSchemeDualCharacters

/-! # Exactness of finite locally free Cartier duality -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace Langlands.GroupScheme.Cartier
namespace FiniteDual

private theorem exact_precomposition {S : Scheme.{u}} {G H J : CommGroupScheme S}
    (i : G ⟶ H) (q : H ⟶ J) [QuasiCompact q.toMul.hom.hom.left]
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i.toMul) q.toMul)
    (M : CommGroupScheme S) :
    Function.Injective (fun y : J ⟶ M => q ≫ y) ∧
      ∀ x : H ⟶ M, i ≫ x = 0 ↔ ∃ y : J ⟶ M, q ≫ y = x := by
  have := hq.1
  have := hq.2.1
  constructor
  · intro y z h
    apply Additive.toMul.injective
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply (cancel_epi q.toMul.hom.hom.left).mp
    exact congrArg (fun f => f.toMul.hom.hom.left) h
  intro x
  constructor
  · intro hx
    have hk : kernelι q.toMul ≫ x.toMul = 0 := by
      apply Grp.hom_ext
      change (kernelι q.toMul).hom.hom ≫ x.toMul.hom.hom = 1
      have hm : (kernelι q.toMul).hom.hom ∈
          (SubgroupFunctor.range i.toMul).carrier (kernel q.toMul).X := by
        rw [← hq.2.2.2]
        exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
      obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hm
      rw [← ha, Category.assoc]
      change a ≫ (i ≫ x).toMul.hom.hom = 1
      rw [hx]; exact MonObj.comp_one _
    exact ⟨Additive.ofMul (FpqcHomDescent.hom q.toMul x.toMul hk),
      congrArg Additive.ofMul (FpqcHomDescent.fac q.toMul x.toMul hk)⟩
  · rintro ⟨y, rfl⟩
    have he : i ≫ q = 0 := by
      apply Additive.toMul.injective
      apply Grp.hom_ext
      apply (mem_range_kernelι_iff q.toMul i.toMul.hom.hom).mp
      rw [hq.2.2.2]
      exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    rw [← Category.assoc, he, Limits.zero_comp]

variable {R : CommRingCat.{u}} {G H J : CommGroupScheme (Spec R)}

private theorem exact_characters (i : G ⟶ H) (q : H ⟶ J) [QuasiCompact q.toMul.hom.hom.left]
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i.toMul) q.toMul)
    (T : Over (Spec R)) :
    Function.Injective (precompose (Gm (Spec R)) q T) ∧
      ∀ x : RelativeHom H (Gm (Spec R)) T, precompose (Gm (Spec R)) i T x = 0 ↔
        ∃ y : RelativeHom J (Gm (Spec R)) T, precompose (Gm (Spec R)) q T y = x := by
  have hb := hq.baseChange T.hom
  rw [← SubgroupFunctor.range_baseChangeHom] at hb
  let r := (CommGroupScheme.baseChange T.hom).map q
  have : QuasiCompact r.toMul.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @QuasiCompact) T.hom q.toMul.hom.hom inferInstance
  exact exact_precomposition ((CommGroupScheme.baseChange T.hom).map i) r hb
    (testBaseChange T (Gm (Spec R)))

attribute [local instance] finiteScheme_isAffine finiteScheme_cocomm finiteScheme_finite
  finiteScheme_projective

variable [IsFinite G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [IsFinite H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  [IsFinite J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

private theorem dual_left_exact (i : G ⟶ H) (q : H ⟶ J)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i.toMul) q.toMul) :
    Mono (schemeDualMap q).toMul.hom.hom ∧
      SubgroupFunctor.range (kernelι (schemeDualMap i).toMul) =
        SubgroupFunctor.range (schemeDualMap q).toMul := by
  have : IsFinite (q.toMul.hom.hom.left ≫ J.X.hom) := by rw [Over.w]; infer_instance
  have : IsFinite q.toMul.hom.hom.left := IsFinite.of_comp _ J.X.hom
  constructor
  · constructor
    intro T y z h
    apply Additive.ofMul.injective
    apply ((schemeDualCharacters J).app (op T)).addCommGroupIsoToAddEquiv.injective
    apply (exact_characters i q hq T).1
    change precompose (Gm (Spec R)) q T ((schemeDualCharacters J).hom.app (op T) (Additive.ofMul y)) =
      precompose (Gm (Spec R)) q T ((schemeDualCharacters J).hom.app (op T) (Additive.ofMul z))
    rw [← schemeDualCharacters_precompose, ← schemeDualCharacters_precompose, h]
  ext T x
  rw [mem_range_kernelι_iff, SubgroupFunctor.mem_range]
  let χ := (schemeDualCharacters H).hom.app (op T) (Additive.ofMul x)
  have he : x ≫ (schemeDualMap i).toMul.hom.hom = 1 ↔ precompose (Gm (Spec R)) i T χ = 0 := by
    change _ ↔ precompose (Gm (Spec R)) i T
      ((schemeDualCharacters H).hom.app (op T) (Additive.ofMul x)) = 0
    rw [← schemeDualCharacters_precompose]
    constructor
    · intro hx
      rw [hx]
      exact map_zero ((schemeDualCharacters G).hom.app (op T)).hom
    · intro hx
      apply Additive.ofMul.injective
      apply ((schemeDualCharacters G).app (op T)).addCommGroupIsoToAddEquiv.injective
      exact hx.trans (map_zero ((schemeDualCharacters G).hom.app (op T)).hom).symm
  rw [he, (exact_characters i q hq T).2]
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨y, hy⟩ := ((schemeDualCharacters J).app (op T)).addCommGroupIsoToAddEquiv.surjective ψ
    refine ⟨y.toMul, ?_⟩
    apply Additive.ofMul.injective
    apply ((schemeDualCharacters H).app (op T)).addCommGroupIsoToAddEquiv.injective
    change (schemeDualCharacters H).hom.app (op T)
      (Additive.ofMul (y.toMul ≫ (schemeDualMap q).toMul.hom.hom)) = χ
    rw [schemeDualCharacters_precompose]
    exact (congrArg (precompose (Gm (Spec R)) q T) hy).trans hψ
  · rintro ⟨y, hy⟩
    refine ⟨(schemeDualCharacters J).hom.app (op T) (Additive.ofMul y), ?_⟩
    rw [← schemeDualCharacters_precompose, hy]

private theorem appTop_injective_spec {A B : CommRingCat.{u}} (f : A ⟶ B)
    (hf : Function.Injective f) : Function.Injective (Spec.map f).appTop := by
  intro a b h
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).1
  apply hf
  change ((Scheme.ΓSpecIso A).hom ≫ f) a = ((Scheme.ΓSpecIso A).hom ≫ f) b
  rw [← Scheme.ΓSpecIso_naturality]
  exact congrArg (fun c => (Scheme.ΓSpecIso B).hom c) h

private theorem dual_injective_appTop (i : G ⟶ H) [Mono i.toMul.hom.hom] :
    Function.Injective (schemeDualMap i).toMul.hom.hom.left.appTop := by
  have : IsFinite (i.toMul.hom.hom.left ≫ H.X.hom) := by rw [Over.w]; infer_instance
  have hi : IsClosedImmersion i.toMul.hom.hom.left :=
    (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨IsFinite.of_comp _ H.X.hom, inferInstance⟩
  let φ := (AffineHopfMorphism.pullback i.toMul).hom
  have hs : Function.Surjective φ := (AffineHopfMorphism.isClosedImmersion_iff_surjective i.toMul).mp hi
  have hd : Function.Injective (dualBialgHom φ) := by
    intro x y he
    apply WithConv.ext
    apply LinearMap.ext
    intro a
    obtain ⟨b, rfl⟩ := hs a
    exact congrArg (fun t => t b) he
  exact appTop_injective_spec (CommRingCat.ofHom (dualBialgHom φ).toAlgHom.toRingHom) hd

end FiniteDual

open FiniteDual

/-- The actual finite dual maps reverse every affine fppf short exact sequence. -/
theorem finiteCartierDualExactness : FiniteCartierDualExactnessStatement.{u} := by
  intro R G H J _ _ _ _ _ _ _ _ _ i q h
  obtain ⟨hi, hq⟩ := quotient_of_affineExact i q h
  obtain ⟨hm, hk⟩ := dual_left_exact i q hq
  obtain ⟨_, _, _⟩ := schemeDual_finiteLocallyFree G
  obtain ⟨_, _, _⟩ := schemeDual_finiteLocallyFree H
  obtain ⟨_, _, _⟩ := schemeDual_finiteLocallyFree J
  exact affineExact_of_quotient (schemeDualMap q) (schemeDualMap i)
    (quotient_of_injective_appTop (schemeDualMap q) (schemeDualMap i) hk (dual_injective_appTop i))

end Langlands.GroupScheme.Cartier
