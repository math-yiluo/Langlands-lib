import Langlands.Correspondence.Laumon.TameFourier
import WeilConjectures.AlgebraicGeometry.ArtinSchreierTrace.ArtinSchreierCoefficientPull
import WeilConjectures.AlgebraicGeometry.SectionTotalOplaxComparisonData

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

section General

variable {Y : Scheme.{u}} {n : ℕ} [NeZero n] {f ζ : Γ(Y, ⊤)} (hζ : ζ ^ n = 1)

/-- The cover of `n`-th roots of `f`, viewed over its base. -/
abbrev kummerCoverOver (Y : Scheme.{u}) (n : ℕ) [NeZero n] (f : Γ(Y, ⊤)) : Over Y :=
  Over.mk (Y.kummerCoverπ n f)

/-- The cover map that multiplies the tautological root by `ζ` raised to the
representative of `a` in `{0, …, n - 1}`. -/
def kummerCoverTranslation (a : ZMod n) : kummerCoverOver Y n f ⟶ kummerCoverOver Y n f :=
  Over.homMk (Scheme.kummerVadd ζ hζ a.val) (Scheme.kummerVadd_comp_π ζ hζ a.val)

theorem kummerCoverTranslation_add (a b : ZMod n) :
    kummerCoverTranslation (f := f) hζ (a + b) =
      kummerCoverTranslation hζ a ≫ kummerCoverTranslation hζ b := by
  apply Over.OverMorphism.ext
  change Scheme.kummerVadd ζ hζ (f := f) (a + b).val =
    Scheme.kummerVadd ζ hζ a.val ≫ Scheme.kummerVadd ζ hζ b.val
  rw [ZMod.val_add, Scheme.kummerVadd_mod, Scheme.kummerVadd_add]

theorem kummerCoverTranslation_natCast (m : ℕ) :
    (kummerCoverTranslation (f := f) hζ (m : ZMod n)).left =
      Scheme.kummerVadd ζ hζ (f := f) m := by
  change Scheme.kummerVadd ζ hζ (f := f) (m : ZMod n).val = _
  rw [ZMod.val_natCast, Scheme.kummerVadd_mod]

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The Kummer character with values in the global sections of the condensed
coefficient ring. -/
def condensedKummerCharacter (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    AddChar (ZMod n) (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :=
  (Profinite.PadicAlgCl.constRingHom.{u} ℓ).toMonoidHom.compAddChar χ

theorem isUnit_kummerCharacterOrder :
    IsUnit (Fintype.card (ZMod n) : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
  rw [ZMod.card]
  have h : (n : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simpa using (IsUnit.mk0 _ h).map (Profinite.PadicAlgCl.constRingHom.{u} ℓ)

/-- The character projector on the pushforward of the coefficients along the
cover of `n`-th roots of `f`. -/
abbrev condensedKummerProjector (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :=
  condensedProjector 𝐐[ℓ] (ZMod n) (kummerCoverOver Y n f)
    (kummerCoverTranslation hζ) (condensedKummerCharacter ℓ χ)

/-- The image of the Kummer character projector on the cover of `n`-th roots
of `f`. -/
abbrev condensedKummerLine (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :=
  image (condensedKummerProjector (f := f) hζ ℓ χ).asHom

theorem condensedKummerProjector_idempotent (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    (condensedKummerProjector (f := f) hζ ℓ χ).asHom ≫
        (condensedKummerProjector (f := f) hζ ℓ χ).asHom =
      (condensedKummerProjector (f := f) hζ ℓ χ).asHom :=
  condensedProjector_idempotent 𝐐[ℓ] _ _ _
    (kummerCoverTranslation_add (f := f) hζ) _ (isUnit_kummerCharacterOrder (n := n) ℓ)

end General

section CoefficientPullback

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ]

private theorem internalPullMonoidal_eq {X Y : Scheme.{u}} (g : X ⟶ Y) :
    ModuleRingedComparison.internalPullMonoidal Λ g =
      CondensedRing.monoidal_upperStar Λ g := by
  apply Functor.Monoidal.toOplaxMonoidal_injective
  unfold ModuleRingedComparison.internalPullMonoidal
  exact ModuleRingedComparison.totalInternalOplax_eq Λ g

private theorem coefficientUnit_eq_internalAdjoint {Y : Scheme.{u}} (σ : Y ⟶ Y) :
    Mod.regularLift ((CondensedRing.lowerStar Λ σ).obj (condensedUnit Λ Y))
        (MonObj.one ≫ condensedPushforwardHom Λ σ) =
      (CondensedRing.upperStarLowerStarAdjunction Λ σ).homEquiv
        (condensedUnit Λ Y) (condensedUnit Λ Y)
        (@Functor.Monoidal.εIso _ _ _ _ _ _ (CondensedRing.upperStar Λ σ)
          (ModuleRingedComparison.internalPullMonoidal Λ σ)).inv := by
  rw [coefficientUnit_eq_adjoint, regularUnitIso, internalPullMonoidal_eq]

omit [IsCommMonObj Λ] in
private theorem lowerStarCongr_app_eq {X Y : Scheme.{u}} {f g : Y ⟶ X} (h : f = g)
    (M : Mod _ (condensedRingObj Λ Y)) :
    (CondensedRing.lowerStarCongr Λ h).hom.app M =
      eqToHom (congrArg (fun t ↦ (CondensedRing.lowerStar Λ t).obj M) h) := by
  subst g
  rfl

private theorem condensedPull_homMk_eq {X Y : Scheme.{u}}
    (π : Y ⟶ X) (σ : Y ⟶ Y) (h : σ ≫ π = π) :
    condensedPull Λ (Over.homMk σ h : Over.mk π ⟶ Over.mk π) =
      (CondensedRing.lowerStar Λ π).map
        ((CondensedRing.upperStarLowerStarAdjunction Λ σ).homEquiv
          (condensedUnit Λ Y) (condensedUnit Λ Y)
          (@Functor.Monoidal.εIso _ _ _ _ _ _ (CondensedRing.upperStar Λ σ)
            (ModuleRingedComparison.internalPullMonoidal Λ σ)).inv) ≫
      (CondensedRing.lowerStarComp Λ σ π).hom.app (condensedUnit Λ Y) ≫
      eqToHom (congrArg (fun t ↦ (CondensedRing.lowerStar Λ t).obj (condensedUnit Λ Y)) h) := by
  calc
    _ = (CondensedRing.lowerStar Λ π).map
          (Mod.regularLift ((CondensedRing.lowerStar Λ σ).obj (condensedUnit Λ Y))
            (MonObj.one ≫ condensedPushforwardHom Λ σ)) ≫
        (CondensedRing.lowerStarComp Λ σ π).hom.app (condensedUnit Λ Y) ≫
        (CondensedRing.lowerStarCongr Λ h).hom.app (condensedUnit Λ Y) := by
      unfold condensedPull
      rfl
    _ = _ := congrArg₂
      (fun a b ↦ (CondensedRing.lowerStar Λ π).map a ≫
        (CondensedRing.lowerStarComp Λ σ π).hom.app (condensedUnit Λ Y) ≫ b)
      (coefficientUnit_eq_internalAdjoint Λ σ)
      (lowerStarCongr_app_eq Λ h (condensedUnit Λ Y))

end CoefficientPullback

section PuncturedLine

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

theorem kummerDeckAction_eq_condensedPull (m : ℕ) :
    (kummerDeckAction k ℓ n hζ₀ m).asHom =
      condensedPull 𝐐[ℓ] (kummerCoverTranslation (f := puncturedCoordinate k)
        (puncturedRootOfUnity_pow k n hζ₀) (m : ZMod n)) := by
  let b : kummerCoverOver _ n (puncturedCoordinate k) ⟶ kummerCoverOver _ n (puncturedCoordinate k) :=
    Over.homMk (Scheme.kummerVadd _ (puncturedRootOfUnity_pow k n hζ₀) m)
      (Scheme.kummerVadd_comp_π _ _ m)
  have hab : kummerCoverTranslation (puncturedRootOfUnity_pow k n hζ₀) (m : ZMod n) = b :=
    Over.OverMorphism.ext (kummerCoverTranslation_natCast _ m)
  rw [hab]
  exact (condensedPull_homMk_eq 𝐐[ℓ] _ _ _).symm

private theorem finEquiv_eq_natCast (m : Fin n) :
    ZMod.finEquiv n m = ((m : ℕ) : ZMod n) := by
  cases n with
  | zero => exact m.elim0
  | succ n =>
    apply ZMod.val_injective (n + 1)
    exact (ZMod.val_natCast_of_lt m.isLt).symm

theorem kummerProjector_eq_condensedKummerProjector (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    kummerProjector k ℓ n hζ₀ χ =
      condensedKummerProjector (f := puncturedCoordinate k)
        (puncturedRootOfUnity_pow k n hζ₀) ℓ χ := by
  classical
  unfold kummerProjector condensedKummerProjector condensedProjector
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun m ↦ ?_
  apply End.ext
  have he : (ZMod.finEquiv n).toEquiv m = ((m : ℕ) : ZMod n) := finEquiv_eq_natCast n m
  simp only [he, kummerDeckAction_eq_condensedPull]
  have hn : IsUnit (n : PadicAlgCl ℓ) := IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hm := hn.map_ringInverse (Profinite.PadicAlgCl.constRingHom.{u} ℓ)
  rw [Ring.inverse_eq_inv, map_natCast] at hm
  simp only [ZMod.card, map_mul, hm, condensedKummerCharacter, MonoidHom.compAddChar_apply]
  rfl

/-- The explicit character summand on the punctured line agrees with the
general root-cover construction. -/
theorem kummerLine_eq_condensedKummerLine (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    kummerLine k ℓ n hζ₀ χ =
      condensedKummerLine (f := puncturedCoordinate k) (puncturedRootOfUnity_pow k n hζ₀) ℓ χ := by
  exact congrArg (fun e : End (kummerPushforward k ℓ n) ↦ image e.asHom)
    (kummerProjector_eq_condensedKummerProjector k ℓ n hζ₀ χ)

end PuncturedLine

end Langlands.Henniart.Laumon
