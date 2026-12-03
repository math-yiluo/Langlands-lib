import Langlands.Correspondence.Laumon.FiniteVanishingStalkReductionProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.AdjunctionShift

/-! # The restriction of the vanishing-cycle action to inertia -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Exactness

variable {D C : Type*} [Category* D] [Category* C] [Abelian C] [HasShift D ℤ]
  [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A triangle endomorphism that is the identity on the first vertex and induces the identity
on the cohomology of the second vertex has square-zero defect on the cohomology of the third
vertex. Its `m`-th power is the identity if multiplication by `m` kills that cohomology. -/
theorem pow_homology_hom₃_eq_one_of_distinguished (H : D ⥤ C) [H.IsHomological]
    {T : Triangle D} (hT : T ∈ distTriang D) (θ : T ⟶ T) (h₁ : θ.hom₁ = 𝟙 _)
    (h₂ : H.map θ.hom₂ = 𝟙 _) (m : ℕ) (hm : m • 𝟙 (H.obj T.obj₃) = 0) :
    (End.of (H.map θ.hom₃)) ^ m = 1 := by
  let d : End (H.obj T.obj₃) := End.of (H.map θ.hom₃ - 𝟙 _)
  have he := H.map_distinguished_exact T.rotate (rot_of_distTriang _ hT)
  have hl : H.map T.mor₂ ≫ d.asHom = 0 := by
    change H.map T.mor₂ ≫ (H.map θ.hom₃ - 𝟙 _) = 0
    rw [Preadditive.comp_sub, Category.comp_id, ← H.map_comp, θ.comm₂,
      H.map_comp, h₂, Category.id_comp, sub_self]
  have hr : d.asHom ≫ H.map T.mor₃ = 0 := by
    change (H.map θ.hom₃ - 𝟙 _) ≫ H.map T.mor₃ = 0
    rw [Preadditive.sub_comp, Category.id_comp, ← H.map_comp, ← θ.comm₃,
      h₁, (shiftFunctor D (1 : ℤ)).map_id, Category.comp_id, sub_self]
  have hd : d * d = 0 := End.ext (he.comp_eq_zero hr hl)
  have hm' : m • d = 0 := by
    apply End.ext
    change m • d.asHom = 0
    rw [← Category.id_comp d.asHom, ← Preadditive.nsmul_comp, hm, zero_comp]
  have hp (n : ℕ) : (1 + d) ^ n = 1 + n • d := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnd : (n • d) * d = 0 := by rw [nsmul_eq_mul, mul_assoc, hd, mul_zero]
      rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, hnd, add_zero, succ_nsmul]
      abel
  have hsum : (1 + d : End (H.obj T.obj₃)) = End.of (H.map θ.hom₃) := by
    apply End.ext
    change 𝟙 _ + (H.map θ.hom₃ - 𝟙 _) = _
    abel
  simpa only [hsum, hm', add_zero] using hp m

end Exactness

section Normalize

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {Y : Scheme.{u}}

local notation "DerivedMod" =>
  DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab)
    (condensedRingObj Λ Y))

/-- Regard a map `Ls^* C ⟶ C` for `s = 𝟙` as an endomorphism of `C`. -/
def normalizeIdentityPullback {s : Y ⟶ Y} {C : DerivedMod} (e : s = 𝟙 Y)
    (a : L((s)^*⟦Λ⟧).obj C ⟶ C) : C ⟶ C :=
  (leftDerivedUpperStarId Λ Y).inv.app C ≫
    eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) e.symm) ≫ a

/-- Normalization cancels the identity-pullback isomorphism before an endomorphism. -/
theorem normalizeIdentityPullback_unit_comp {s : Y ⟶ Y} {C : DerivedMod} (e : s = 𝟙 Y)
    (g : C ⟶ C) :
    normalizeIdentityPullback Λ e
      (eqToHom (congrArg (fun f => (L((f)^*⟦Λ⟧)).obj C) e) ≫
        (leftDerivedUpperStarId Λ Y).hom.app C ≫ g) = g := by
  subst s
  simp [normalizeIdentityPullback]

/-- The normalization of the induced pullback on a triangle has the normalized maps
as its three components. -/
theorem exists_normalizeIdentityPullback_triangle {s : Y ⟶ Y} (e : s = 𝟙 Y)
    {T : Triangle DerivedMod} (θ : (L((s)^*⟦Λ⟧)).mapTriangle.obj T ⟶ T) :
    ∃ θ' : T ⟶ T,
      θ'.hom₁ = normalizeIdentityPullback Λ e θ.hom₁ ∧
      θ'.hom₂ = normalizeIdentityPullback Λ e θ.hom₂ ∧
      θ'.hom₃ = normalizeIdentityPullback Λ e θ.hom₃ := by
  subst s
  let β := leftDerivedUpperStarId Λ Y
  let i := (Functor.mapTriangleIdIso _).inv.app T ≫ (Functor.mapTriangleIso β).inv.app T
  exact ⟨i ≫ θ, by simp [i, β, Functor.mapTriangleIdIso, normalizeIdentityPullback],
    by simp [i, β, Functor.mapTriangleIdIso, normalizeIdentityPullback],
    by simp [i, β, Functor.mapTriangleIdIso, normalizeIdentityPullback]⟩

/-- Normalizing the pullback-square comparison of two identities, followed by the
projection comparison, gives the identity on the composite pullback. -/
theorem normalizeIdentityPullback_pullbackSquareComparison {Z X : Scheme.{u}}
    {i : Y ⟶ Z} {s : Y ⟶ Y} {t : Z ⟶ Z} {q : Z ⟶ X}
    (hs : s = 𝟙 Y) (ht : t = 𝟙 Z) (sq : CommSq i s t i) (h : t ≫ q = q)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    normalizeIdentityPullback Λ hs
      ((pullbackSquareComparison Λ sq).hom.app (L((q)^*⟦Λ⟧).obj B) ≫
        L((i)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ h).inv.app B)) = 𝟙 _ := by
  subst s t
  let C := L((q)^*⟦Λ⟧).obj B
  have hu : (leftDerivedUpperStarCompOfEq Λ h).inv.app B =
      (leftDerivedUpperStarId Λ Z).hom.app C := by
    have h' := eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app Λ rfl h B
    simpa only [eqToHom_refl, Category.id_comp] using h'
  have hc := pullbackSquareComparison_hom_app_comp_map_of_eq_id Λ rfl rfl sq
    ((leftDerivedUpperStarId Λ Z).hom.app C) (by simp)
  simp only [eqToHom_refl, Category.id_comp] at hc
  rw [hu, hc]
  simp only [normalizeIdentityPullback, eqToHom_refl, Category.id_comp]
  exact Iso.inv_hom_id_app (leftDerivedUpperStarId Λ Y) (L((i)^*⟦Λ⟧).obj C)

end Normalize

end Langlands.Henniart.Laumon
