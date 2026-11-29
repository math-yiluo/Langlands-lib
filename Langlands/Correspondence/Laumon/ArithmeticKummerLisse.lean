import Langlands.Correspondence.Laumon.ArithmeticKummerEvaluation
import Langlands.Correspondence.Laumon.ArithmeticFourierPuncturedPlane
import Langlands.Correspondence.Laumon.CondensedCharacterCoverAdjoint
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

set_option maxHeartbeats 800000 in
private theorem isLocallyFree_of_etale_trivialization
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {T Y : Scheme.{u}} (π : T ⟶ Y) [Etale π] (hs : Function.Surjective π.base)
    {M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)}
    (h : Mod.IsFree (condensedRingObj Λ T) ((CondensedRing.upperStar Λ π).obj M)) :
    IsLocallyFree (condensedRingObj Λ Y) M := by
  have hc : Presieve.singleton π ∈ Scheme.proetalePrecoverage Y :=
    Scheme.etalePrecoverage_le_proetalePrecoverage Y
      ((Scheme.singleton_mem_precoverage_iff (P := @AlgebraicGeometry.Etale) π).2
        ⟨hs, inferInstance⟩)
  let V : Scheme.Cover.{u} Scheme.proetalePrecoverage Y := .singleton π hc
  have ht := isFree_mapMod_of_isFree_upperStar (Λ := Λ) π h
  exact ⟨V, fun _ ↦ ht⟩

private theorem isFree_of_regularIso
    {C : Type*} [Category C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    {R : C} [MonObj R] [PreservesFiniteColimits (tensorLeft R)]
    {M : Mod C R} (e : M ≅ Mod.regular R) : Mod.IsFree R M :=
  ⟨1, ⟨e ≪≫ (biproductUniqueIso (fun _ : Fin 1 ↦ Mod.regular R)).symm⟩⟩

private theorem isLocallyFree_of_etale_adjoint
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {Y : Scheme.{u}} (Q : Over Y) [Etale Q.hom] (hs : Function.Surjective Q.hom.base)
    {M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)}
    (i : M ⟶ (CondensedRing.lowerStar Λ Q.hom).obj (condensedUnit Λ Q.left))
    (hi : IsIso ((CondensedRing.upperStar Λ Q.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Q.hom).counit.app (condensedUnit Λ Q.left))) :
    IsLocallyFree (condensedRingObj Λ Y) M :=
  isLocallyFree_of_etale_trivialization Λ Q.hom hs (isFree_of_regularIso (@asIso _ _ _ _ _ hi))

section LocalFreeness

variable {Y : Scheme.{u}} [ConnectedSpace Y] {n : ℕ} [NeZero n] {f ζ : Γ(Y, ⊤)}

/-- On the finite étale root cover the character image is free of rank one. -/
theorem isLocallyFree_condensedKummerLine (hζ : ζ ^ n = 1)
    (ℓ : ℕ) [Fact ℓ.Prime] (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (hprim : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    IsLocallyFree (condensedRingObj 𝐐[ℓ] Y) (condensedKummerLine (f := f) hζ ℓ χ) := by
  let Q := kummerCoverOver Y n f
  let : Etale Q.hom := (Scheme.kummerFiniteEtale hn hf).obj.prop
  have hs : Function.Surjective Q.hom.base :=
    (Scheme.EtaleTorsor.kummer ζ hζ hn hf s hprim).surjective.surj
  exact isLocallyFree_of_etale_adjoint 𝐐[ℓ] Q hs
    (image.ι (condensedKummerProjector (f := f) hζ ℓ χ).asHom)
    (isIso_character_coverAdjoint_over 𝐐[ℓ] Q (ZMod n)
      (kummerCoverAction hζ) (condensedKummerCharacter ℓ χ)
      (isUnit_kummerCharacterOrder (n := n) ℓ) (kummerCover_split hζ hn hf s hprim))

end LocalFreeness

section FiniteField

variable {k : Type u} [Field k] {n : ℕ} {ζ₀ : k}

/-- The constant section with value `ζ₀` on a scheme over the base field. -/
def kummerConstantRoot (Y : Over (Spec (.of k))) (ζ₀ : k) : Γ(Y.left, ⊤) :=
  Y.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv.hom ζ₀)

theorem kummerConstantRoot_pow (Y : Over (Spec (.of k))) (hζ₀ : IsPrimitiveRoot ζ₀ n) :
    kummerConstantRoot Y ζ₀ ^ n = 1 := by
  rw [kummerConstantRoot, ← map_pow, ← map_pow, hζ₀.pow_eq_one, map_one, map_one]

theorem kummerConstantRoot_map {X Y : Over (Spec (.of k))} (g : X ⟶ Y) (ζ₀ : k) :
    g.left.appTop (kummerConstantRoot Y ζ₀) = kummerConstantRoot X ζ₀ := by
  rw [kummerConstantRoot, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Over.w]
  rfl

theorem kummerConstantRoot_isPrimitiveRoot {Ω : Type u} [Field Ω]
    (Y : Over (Spec (.of k))) (s : Spec (.of Ω) ⟶ Y.left)
    (hζ₀ : IsPrimitiveRoot ζ₀ n) :
    IsPrimitiveRoot ((Scheme.pointRingHom s).hom (kummerConstantRoot Y ζ₀)) n := by
  let a : k →+* Ω := (Scheme.pointRingHom s).hom.comp
    (Y.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  exact hζ₀.map_of_injective a.injective

/-- A primitive root over a finite field has order invertible in that field. -/
theorem kummerExponent_isUnit [Fintype k] [NeZero n] (hζ₀ : IsPrimitiveRoot ζ₀ n) :
    IsUnit (n : k) := by
  obtain ⟨m, hm⟩ := hζ₀.dvd_of_pow_eq_one (Fintype.card k - 1)
    (FiniteField.pow_card_sub_one_eq_one _ (hζ₀.ne_zero (NeZero.ne n)))
  have h : (n : k) * (m : k) = -1 := by
    rw [← Nat.cast_mul, ← hm, Nat.cast_sub (Fintype.card_pos (α := k)),
      FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
  exact IsUnit.of_mul_eq_one (-(m : k)) (by rw [mul_neg, h, neg_neg])

theorem kummerExponent_isUnit_section [Fintype k] [NeZero n] (Y : Over (Spec (.of k)))
    (hζ₀ : IsPrimitiveRoot ζ₀ n) : IsUnit (n : Γ(Y.left, ⊤)) := by
  let a := Y.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  simpa only [map_natCast] using (kummerExponent_isUnit hζ₀).map a

end FiniteField

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

theorem isLocallyFree_kummerLine (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    IsLocallyFree (condensedRingObj 𝐐[ℓ] (fourierPuncturedLine k).left)
      (kummerLine k ℓ n hζ₀ χ) := by
  rw [kummerLine_eq_condensedKummerLine]
  let a := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let s : Spec (.of (AlgebraicClosure k)) ⟶ (fourierPuncturedLine k).left := puncturedLineOne k a
  exact isLocallyFree_condensedKummerLine (puncturedRootOfUnity_pow k n hζ₀) ℓ
    (kummerExponent_isUnit_section (fourierPuncturedLine k) hζ₀) (gmCoordinate_isUnit k)
    s (kummerConstantRoot_isPrimitiveRoot (fourierPuncturedLine k) s hζ₀) χ

end Langlands.Henniart.Laumon
