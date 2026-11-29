import Langlands.MathlibBase
import WeilConjectures.SmoothPurity.TateTwistPullback
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsCover
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.WeaklyEtaleProjection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleBraided

/-! # Tensor inverse of the arithmetic Tate sheaf -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.ProEtale.CondensedRing.monoidal_upperStar
attribute [local instance 2000] Mod.monoidalCategory Mod.monoidalClosed

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.ProEtale

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private def upperStarTateTwistNatIsoUnit {X Y : Scheme.{u}} (g : Y ⟶ X)
    (e : (CondensedRing.upperStar Λ g).obj (tateTwistOne X ℓ) ≅ 𝟙_ _) :
    (d : ℕ) → (CondensedRing.upperStar Λ g).obj (tateTwistNat X ℓ d) ≅ 𝟙_ _
  | 0 => Functor.mapUnitIsoUnit _
  | d + 1 => Functor.mapTensorObjIsoUnit _ (upperStarTateTwistNatIsoUnit g e d) e

private theorem nonempty_upperStarTateTwistOneIsoUnit {X Y : Scheme.{u}}
    (g : Y ⟶ X) [WeaklyEtale g] (f : Y ⟶ Spec (.of (SeparableClosure k))) :
    Nonempty ((CondensedRing.upperStar Λ g).obj (tateTwistOne X ℓ) ≅ 𝟙_ _) := by
  have : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  have : NeZero (ℓ : SeparableClosure k) :=
    ‹NeZero (ℓ : k)›.of_injective (algebraMap k (SeparableClosure k)).injective
  obtain ⟨ζ, hζ, hζ'⟩ := IsSepClosed.exists_isPrimitiveRoot_pow_eq (SeparableClosure k) ℓ
  exact ⟨upperStarExtendScalarsIsoUnit g (Profinite.padicIntRingObjToPadicAlgCl ℓ) _
    (upperStarMapModTateModuleIsoUnit g f ℓ hζ hζ')⟩

section Reflection

variable (A : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj A] [IsCommMonObj A]

open CategoryTheory.Functor.LaxMonoidal

private theorem isIso_upperStar_map_ev_of_unit
    {X Y : Scheme.{u}} (g : Y ⟶ X) [WeaklyEtale g]
    {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj A X)}
    (b : Nonempty ((CondensedRing.upperStar A g).obj M ≅ 𝟙_ _)) :
    IsIso ((CondensedRing.upperStar A g).map ((ihom.ev M).app (𝟙_ _))) := by
  obtain ⟨e⟩ := b
  let P := CondensedRing.upperStar A g
  have h : IsInvertible (P.obj M) :=
    (isInvertible_iff_of_braided _).2 ⟨𝟙_ _, ⟨ρ_ _ ≪≫ e⟩⟩
  have hcmp : IsIso (ihomComparison P M) :=
    CondensedRing.isIso_ihomComparison_upperStar_of_weaklyEtale A g M
  have := NatIso.isIso_app_of_isIso (ihomComparison P M) (𝟙_ _)
  have := h.isIso_ev (P.obj (𝟙_ _))
  have : IsIso (μ P M ((ihom M).obj (𝟙_ _)) ≫ P.map ((ihom.ev M).app (𝟙_ _))) := by
    rw [← ihomComparison_ev P M (𝟙_ _)]
    infer_instance
  exact IsIso.of_isIso_comp_left (μ P M ((ihom M).obj (𝟙_ _))) (P.map ((ihom.ev M).app (𝟙_ _)))

private theorem isInvertible_of_upperStar_unit_of_cover {X : Scheme.{u}}
    (cover : Scheme.Cover.{u} Scheme.proetalePrecoverage X)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj A X))
    (h : ∀ i, Nonempty ((CondensedRing.upperStar A (cover.f i)).obj M ≅ 𝟙_ _)) :
    IsInvertible M := by
  let e := (ihom.ev M).app (𝟙_ _)
  have he : ∀ i, IsIso ((CondensedRing.upperStar A (cover.f i)).map e) := by
    intro i
    have : WeaklyEtale (cover.f i) :=
      Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ cover.mem₀ (.mk i)
    exact isIso_upperStar_map_ev_of_unit A (cover.f i) (h i)
  have : IsIso e := isIso_of_isIso_upperStar_map_of_cover A e cover he
  exact (isInvertible_iff_of_braided _).2 ⟨_, ⟨asIso e⟩⟩

end Reflection

set_option maxHeartbeats 500000 in
/-- The arithmetic Tate sheaf in a nonnegative degree is tensor-invertible. -/
theorem isInvertible_tateTwistNat {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (d : ℕ) :
    IsInvertible (tateTwistNat X ℓ d) := by
  let cover := Scheme.sepClosureCover f
  apply isInvertible_of_upperStar_unit_of_cover Λ cover
  intro i
  have : WeaklyEtale (cover.f i) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ cover.mem₀ (.mk i)
  let q : cover.X i ⟶ Spec (.of (SeparableClosure k)) :=
    pullback.snd f (Scheme.specSepClosureHom k)
  exact (nonempty_upperStarTateTwistOneIsoUnit ℓ (cover.f i) q).map
    (fun e ↦ upperStarTateTwistNatIsoUnit ℓ (cover.f i) e d)

/-- Evaluation identifies a positive Tate sheaf tensored with its opposite twist
with the unit. -/
def tateTwistTensorNegIso {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (d : ℕ) :
    tateTwist X ℓ (Int.ofNat (d + 1)) ⊗ tateTwist X ℓ (Int.negSucc d) ≅ 𝟙_ _ :=
  let P := tateTwistNat X ℓ (d + 1)
  haveI := (isInvertible_tateTwistNat ℓ f (d + 1)).isIso_ev (𝟙_ _)
  asIso ((ihom.ev P).app (𝟙_ _))

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The two opposite arithmetic Tate sheaves in degree zero tensor to the unit
of the bounded constructible derived category. -/
def boundedConstructibleTateTwistTensorNegIso (d : ℕ) :
    boundedConstructibleTateTwist ℓ X (Int.ofNat (d + 1)) 0 ⊗
      boundedConstructibleTateTwist ℓ X (Int.negSucc d) 0 ≅ 𝟙_ _ := by
  let A := tateTwist X.left ℓ (Int.ofNat (d + 1))
  let B := tateTwist X.left ℓ (Int.negSucc d)
  let S := DerivedCategory.singleFunctor (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
    (condensedRingObj Λ X.left)) 0
  haveI : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  have hA : ObjectProperty.flat A := (isLocallyFree_tateTwist ℓ X.hom (Int.ofNat (d + 1))).flat
  letI : PreservesFiniteLimits (tensorLeft A) := hA.1.preservesFiniteLimits
  let eA := (shiftFunctorZero _ ℤ).app (S.obj A)
  let eB := (shiftFunctorZero _ ℤ).app (S.obj B)
  apply (boundedConstructible (condensedRingObj Λ X.left)).fullyFaithfulι.preimageIso
  exact (eA ⊗ᵢ eB) ≪≫ (derivedTensorSingleIso A).symm.app (S.obj B) ≪≫
    (tensorLeft A).leftDerivedFunctorIsoMapDerivedCategory.app (S.obj B) ≪≫
    ((tensorLeft A).mapDerivedCategorySingleFunctor 0).app B ≪≫
    S.mapIso (tateTwistTensorNegIso ℓ X.hom d) ≪≫ DerivedCategory.singleFunctorObjUnitIso _

/-- The negative and positive arithmetic twists compose to the identity. -/
def arithmeticNegativeTateTwistCompPositiveIso (d : ℕ) :
    tensorRight (boundedConstructibleTateTwist ℓ X (Int.negSucc d) 0) ⋙
      tensorRight (boundedConstructibleTateTwist ℓ X (Int.ofNat (d + 1)) 0) ≅ 𝟭 _ :=
  let e := boundedConstructibleTateTwistTensorNegIso ℓ X d
  (tensorRightEquivalenceOfTensorIso e (β_ _ _ ≪≫ e)).counitIso

end AlgebraicGeometry.ProEtale.CondensedRing

