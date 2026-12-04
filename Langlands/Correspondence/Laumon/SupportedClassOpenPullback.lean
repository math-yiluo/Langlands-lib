import Langlands.Correspondence.Laumon.ConstantSupportedClass
import WeilConjectures.SmoothPurity.UpperShriekSmoothBaseChange

/-!
# Open pullback with fixed support

An open immersion through which the support factors determines the coefficients
of a supported class by restriction. Exceptional adjunction reduces this to open
exceptional base change and full faithfulness of pullback along the identity.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {B U X : Over (Spec (.of k))}
  [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [IsSeparated B.hom]
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "E[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "A[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f
local notation "unit(" W ")" => (𝟙_ D[W])
local notation "ε" => Functor.Monoidal.εIso

variable {i : B ⟶ X} {a : B ⟶ U} {v : U ⟶ X} [IsOpenImmersion v.left]

set_option backward.isDefEq.respectTransparency false in
/-- An open pullback is bijective on classes with unchanged support. -/
theorem supportedClassPullback_bijective_of_open (sq : IsPullback (𝟙 B) a i v)
    (M : D[X]) : Function.Bijective (supportedClassPullback ℓ sq (M := M)) := by
  have := isIso_upperShriekBaseChange_of_isOpenImmersion_right ℓ sq M
  let FF : L[𝟙 B].FullyFaithful := (Functor.FullyFaithful.ofFullyFaithful (𝟭 D[B])).ofIso
    (boundedConstructibleUpperStarId Λ ℓ B).symm
  let ex := upperShriekBaseChange ℓ sq M
  let e := A[i].homEquiv unit(B) M
  let e' := A[a].homEquiv unit(B) (L[v].obj M)
  constructor
  · intro z w h
    apply e.injective
    apply FF.map_injective
    have h' := congrArg e' h
    simpa only [e', homEquiv_supportedClassPullback, cancel_epi, cancel_mono] using h'
  · intro w
    let b := FF.preimage ((ε L[𝟙 B]).inv ≫ e' w ≫ inv ex)
    refine ⟨e.symm b, e'.injective ?_⟩
    dsimp only [e']
    rw [homEquiv_supportedClassPullback]
    change (ε L[𝟙 B]).hom ≫ L[𝟙 B].map (e (e.symm b)) ≫ ex = e' w
    have hb : L[𝟙 B].map b = (ε L[𝟙 B]).inv ≫ e' w ≫ inv ex := FF.map_preimage _
    rw [Equiv.apply_symm_apply, hb]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The bijection on classes with unchanged support also applies to coefficients from the field. -/
theorem supportedClassPullbackFromPoint_bijective_of_open (sq : IsPullback (𝟙 B) a i v)
    (T : D[(point k)]) : Function.Bijective (supportedClassPullbackFromPoint ℓ T sq) := by
  obtain ⟨hi, hs⟩ := supportedClassPullback_bijective_of_open ℓ sq (L[toPoint X].obj T)
  constructor
  · intro b c h
    apply hi
    simpa only [supportedClassPullbackFromPoint_apply, cancel_mono] using h
  · intro z
    obtain ⟨w, hw⟩ := hs (z ≫ (upperStarFromPointIso ℓ T v).inv)
    exact ⟨w, by rw [supportedClassPullbackFromPoint_apply, hw, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]⟩

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.supportedClassPullbackFromPoint_bijective_of_open
