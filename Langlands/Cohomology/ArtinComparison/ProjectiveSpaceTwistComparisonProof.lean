import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistAlgebraicFrame
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistComparison
import Langlands.Cohomology.ArtinComparison.ComplexModuleDirectImageComposition
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow

/-! # The direct-image comparison on the twists of complex projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology
open TopologicalSpace SheafOfModules
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

section IsIso

/-- A morphism of sheaves of modules that is bijective on all sections is an isomorphism. -/
theorem isIso_of_bijective {X : TopCat.{0}} {S : X.Sheaf RingCat.{0}}
    {M N : SheafOfModules.{0} S} (f : M ⟶ N)
    (hf : ∀ V : (Opens X)ᵒᵖ, Function.Bijective (f.val.app V)) : IsIso f := by
  let e := PresheafOfModules.isoMk (M₁ := M.val) (M₂ := N.val)
    (fun V ↦ (LinearEquiv.ofBijective (f.val.app V).hom (hf V)).toModuleIso)
    (fun _ _ g ↦ f.val.naturality g)
  have he : e.hom = (SheafOfModules.forget S).map f := rfl
  have : IsIso ((SheafOfModules.forget S).map f) := by
    rw [← he]
    infer_instance
  exact (fullyFaithfulForget S).isIso_of_isIso_map f

end IsIso

section Frame

variable (n D : ℕ) (Y : Over (Spec (.of ℂ)))

/-- The direct image `π_* 𝒪(D)` of the twist along `π : ℙⁿ_Y ⟶ Y`. -/
abbrev twistDirect : Y.left.Modules :=
  (Scheme.Modules.pushforward (proj n Y)).obj (twistX n D Y)

/-- The monomial `X^α` as a global section of `π_* 𝒪(D)`. -/
abbrev monomialDirect (α : Exponent n D) : (twistDirect n D Y).val.obj (op ⊤) :=
  monomialOver n D Y α ⊤

theorem monomialDirect_restrict (α : Exponent n D) {W : Y.left.Opens} (hW : W ≤ ⊤) :
    (twistDirect n D Y).val.map (homOfLE hW).op (monomialDirect n D Y α) =
      monomialOver n D Y α W := by
  change (twistX n D Y).val.map _ ((twistX n D Y).val.map _ (monomialX n D Y α)) = _
  rw [← PresheafOfModules.map_comp_apply]
  rfl

theorem twistDirect_bijective [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (W : Y.left.Opens) (hW : W ≤ ⊤) :
    Function.Bijective fun c : Exponent n D → Y.left.ringCatSheaf.obj.obj (op W) ↦
      ∑ α, c α • (twistDirect n D Y).val.map (homOfLE hW).op (monomialDirect n D Y α) := by
  have h : (fun c : Exponent n D → Y.left.ringCatSheaf.obj.obj (op W) ↦
      ∑ α, c α • (twistDirect n D Y).val.map (homOfLE hW).op (monomialDirect n D Y α)) =
      algCombination n D Y W := by
    funext c
    unfold algCombination
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [monomialDirect_restrict]
    rfl
  rw [h]
  exact algCombination_bijective n D Y W

/-- The monomials `X^α` of degree `D` form a global frame of `π_* 𝒪(D)` over a reduced base. -/
def twistFrame [IsReduced Y.left] [LocallyOfFiniteType Y.hom] :
    free (Exponent n D) ≅ (twistDirect n D Y).over ⊤ :=
  LocalFrame.ofSections (monomialDirect n D Y) (twistDirect_bijective n D Y)

end Frame

section Comparison

variable (n D : ℕ) (Y : Over (Spec (.of ℂ)))

/-- The comparison map `(π_* 𝒪(D))ᵃⁿ ⟶ πᵃⁿ_* 𝒪(D)ᵃⁿ`. -/
abbrev twistComparison :=
  (complexModuleDirectImageComparison (complexProjectiveSpaceProjection n Y)).app (twistX n D Y)

/-- The comparison map sends the analytification of an algebraic section over `U` to the
restriction of its analytification to the complex points over `U`. -/
theorem twistComparison_unit (U : Y.left.Opens)
    (s : (twistX n D Y).val.obj (op (proj n Y ⁻¹ᵁ U))) :
    (twistComparison n D Y).val.app (op (complexZariskiOpen Y U))
        (((complexModuleAnalytificationAdjunction Y).unit.app (twistDirect n D Y)).val.app
          (op U) s) =
      (twistAn n D Y).val.map (homOfLE (preimageAn_le n Y U)).op
        (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
          (op (proj n Y ⁻¹ᵁ U)) s) := by
  have h := unit_mateEquiv_symm (complexModuleAnalytificationAdjunction (complexProjectiveSpace n Y))
    (complexModuleAnalytificationAdjunction Y)
    (complexModuleDirectImageSquareIso (complexProjectiveSpaceProjection n Y)).hom (twistX n D Y)
  have h' := congrArg (fun φ ↦ φ.val.app (op U) s) h
  exact h'.symm

theorem monomialCombination_sub (V : Opens (complexPoints Y))
    (a a' : Exponent n D → complexHolomorphicSections Y V) :
    monomialCombination n D Y V (a - a') =
      monomialCombination n D Y V a - monomialCombination n D Y V a' := by
  unfold monomialCombination
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Pi.sub_apply, map_sub, sub_smul]

theorem monomialCombination_bijective (V : Opens (complexPoints Y)) :
    Function.Bijective (monomialCombination n D Y V) := by
  refine ⟨fun a a' h ↦ ?_, fun s ↦ ?_⟩
  · rw [← sub_eq_zero]
    apply eq_zero_of_monomialCombination_eq_zero
    rw [monomialCombination_sub, h, sub_self]
  · obtain ⟨a, ha⟩ := exists_eq_monomialCombination V s
    exact ⟨a, ha.symm⟩

variable [IsReduced Y.left] [LocallyOfFiniteType Y.hom]

/-- The analytic frame of `(π_* 𝒪(D))ᵃⁿ` given by the monomials. -/
abbrev twistAnFrame := LocalFrame.analyticFrame (R := Y) (twistFrame n D Y)

theorem twistComparison_frameBasis {V : Opens (complexPoints Y)}
    (hV : V ≤ complexZariskiOpen Y ⊤) (α : Exponent n D) :
    (twistComparison n D Y).val.app (op V) (LocalFrame.frameBasis (twistAnFrame n D Y) hV α) =
      monomialOn n D Y α (preimageAn n Y V) := by
  have h1 := LocalFrame.frameBasis_restrict (twistAnFrame n D Y)
    (complexZariskiOpen_mono Y (le_refl (⊤ : Y.left.Opens))) hV α
  have h2 := LocalFrame.unit_frameBasis (R := Y) (twistFrame n D Y) (le_refl ⊤) α
  have h3 : LocalFrame.frameBasis (twistFrame n D Y) (le_refl ⊤) α =
      (twistDirect n D Y).val.map (homOfLE (le_refl ⊤)).op (monomialDirect n D Y α) :=
    LocalFrame.frameBasis_ofSections (monomialDirect n D Y) (twistDirect_bijective n D Y)
      (le_refl ⊤) α
  have e1 : LocalFrame.frameBasis (twistAnFrame n D Y) hV α =
      ((complexModuleAnalytification Y).obj (twistDirect n D Y)).val.map (homOfLE hV).op
        (((complexModuleAnalytificationAdjunction Y).unit.app (twistDirect n D Y)).val.app
          (op ⊤) (monomialOver n D Y α ⊤)) := by
    rw [← monomialDirect_restrict n D Y α (le_refl ⊤), ← h3, h2, h1]
  rw [e1]
  have e2 := PresheafOfModules.naturality_apply (twistComparison n D Y).val (homOfLE hV).op
    (((complexModuleAnalytificationAdjunction Y).unit.app (twistDirect n D Y)).val.app
      (op ⊤) (monomialOver n D Y α ⊤))
  refine e2.trans ?_
  rw [twistComparison_unit n D Y ⊤ (monomialOver n D Y α ⊤), restrict_unit_monomialOver]
  change (twistAn n D Y).val.map _ ((twistAn n D Y).val.map _ (monomialAn n D Y α)) = _
  rw [← PresheafOfModules.map_comp_apply]
  rfl

theorem twistComparison_bijective (V : Opens (complexPoints Y)) :
    Function.Bijective ((twistComparison n D Y).val.app (op V)) := by
  have hV : V ≤ complexZariskiOpen Y ⊤ := fun _ _ ↦ trivial
  let e := LocalFrame.frameBasis (twistAnFrame n D Y) hV
  have key : ∀ a, (twistComparison n D Y).val.app (op V) (e.equivFun.symm a) =
      monomialCombination n D Y V a := by
    intro a
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    unfold monomialCombination
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, twistComparison_frameBasis]
    rfl
  have hcomp : (fun x ↦ (twistComparison n D Y).val.app (op V) x) =
      monomialCombination n D Y V ∘ e.equivFun := by
    funext x
    rw [Function.comp_apply, ← key, LinearEquiv.symm_apply_apply]
  have hb := (monomialCombination_bijective n D Y V).comp e.equivFun.bijective
  rw [← hcomp] at hb
  exact hb

instance isIso_twistComparison : IsIso (twistComparison n D Y) :=
  isIso_of_bijective _ fun V ↦ twistComparison_bijective n D Y V.unop

end Comparison

end Langlands.Cohomology.ArtinComparison.TwistFrames

namespace Langlands.Cohomology.ArtinComparison

open TwistFrames Stacks.Ample Stacks.AmpleProjectiveImmersion

/-- Relative GAGA for the nonnegative twists of projective space over a reduced affine complex
base of finite type. -/
theorem projectiveSpaceTwistComparison : ProjectiveSpaceTwistComparisonStatement := by
  intro Y _ _ _ n d
  let e : tensorPowModule (projectiveSpaceOver n Y.left) (projectiveSpaceTwistingSheaf n Y.left)
      (d : ℤ) ≅ twistX n d Y :=
    Stacks.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso n Y.left d ≪≫
      (Scheme.Modules.pullback (toIntegral Y)).mapIso (eqToIso (by
        unfold integralTwist twistIndex
        rw [Nat.cast_one, mul_one]))
  let c := complexModuleDirectImageComparison (complexProjectiveSpaceProjection n Y)
  have h := c.naturality e.hom
  have : IsIso (c.app (twistX n d Y)) := isIso_twistComparison n d Y
  have : IsIso ((complexModuleAnalytification (complexProjectiveSpace n Y) ⋙
      complexModulePushforward (complexProjectiveSpaceProjection n Y)).map e.hom) :=
    Iso.isIso_hom ((complexModuleAnalytification (complexProjectiveSpace n Y) ⋙
      complexModulePushforward (complexProjectiveSpaceProjection n Y)).mapIso e)
  have : IsIso ((Scheme.Modules.pushforward (proj n Y) ⋙
      complexModuleAnalytification Y).map e.hom) :=
    Iso.isIso_hom ((Scheme.Modules.pushforward (proj n Y) ⋙
      complexModuleAnalytification Y).mapIso e)
  have : IsIso ((Scheme.Modules.pushforward (proj n Y) ⋙
      complexModuleAnalytification Y).map e.hom ≫ c.app (twistX n d Y)) :=
    IsIso.comp_isIso
  exact IsIso.of_isIso_fac_right h.symm

end Langlands.Cohomology.ArtinComparison
