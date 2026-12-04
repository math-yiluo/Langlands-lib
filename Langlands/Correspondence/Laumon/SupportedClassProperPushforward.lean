import Langlands.Correspondence.Laumon.SupportedClassAdjunction
import Langlands.Correspondence.Laumon.SupportedClassBorelMoore
import WeilConjectures.TraceFormula.IntegralPointThickening

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

private theorem supportedPushforward_aux
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃} {H : C₁ ⥤ C₃}
    {F' : C₂ ⥤ C₁} {G' : C₃ ⥤ C₂} {H' : C₃ ⥤ C₁}
    (aF : F ⊣ F') (aG : G ⊣ G') (aH : H ⊣ H') (c : H ≅ F ⋙ G)
    {O₁ : C₁} {O₂ : C₂} {O₃ : C₃}
    (dF : F'.obj O₂ ≅ O₁) (dG : G'.obj O₃ ≅ O₂) (dH : H'.obj O₃ ≅ O₁)
    (hc : c.hom.app O₁ ≫ G.map (F.map dF.inv ≫ aF.counit.app O₂) ≫ G.map dG.inv ≫
      aG.counit.app O₃ = H.map dH.inv ≫ aH.counit.app O₃)
    {U : C₁} {V : C₂} (v : V ⟶ F.obj U) (ξ : H.obj U ⟶ O₃) :
    (aG.homEquiv V O₃) ((G.map v ≫ c.inv.app U) ≫ ξ) ≫ dG.hom =
      v ≫ (aF.homEquiv U O₂).symm (((aH.homEquiv U O₃) ξ ≫ dH.hom) ≫ dF.inv) := by
  let α := (aH.homEquiv U O₃) ξ
  let γ := α ≫ dH.hom
  have hξ : H.map γ ≫ H.map dH.inv ≫ aH.counit.app O₃ = ξ := by
    rw [← H.map_comp_assoc, show γ ≫ dH.inv = α by
      simp only [γ, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
    exact (aH.homEquiv_counit (g := α)).symm.trans ((aH.homEquiv U O₃).symm_apply_apply ξ)
  have hT : c.inv.app U ≫ ξ =
      G.map (F.map γ) ≫ G.map (F.map dF.inv ≫ aF.counit.app O₂) ≫ G.map dG.inv ≫
        aG.counit.app O₃ := by
    have hn := c.inv.naturality γ
    simp only [Functor.comp_map] at hn
    rw [← hξ, ← reassoc_of% hn, ← hc, Iso.inv_hom_id_app_assoc]
  rw [← cancel_mono dG.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (aG.homEquiv V O₃).symm.injective
  simp only [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [hT]
  simp only [γ, α, Functor.map_comp, Category.assoc]

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" Z => Dᵇc(Over.left Z)⟦Λ⟧
local notation "L" => boundedConstructibleUpperStar Λ ℓ
local notation "P" => boundedConstructibleLowerShriek ℓ
local notation "Pcomp" => boundedConstructibleLowerShriekComp_padicAlgCl ℓ
local notation "adjR" => boundedConstructibleUpperShriekAdjunction ℓ

section Pushforward

variable {X Y W : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]

/-- For a proper universal homeomorphism the proper unit class is an isomorphism. -/
theorem isIso_properUnitClass_of_universalHomeomorphism (f : X ⟶ Y) [IsProper f.left]
    [IsUniversalHomeomorphism f.left] : IsIso (properUnitClass ℓ f) := by
  have := isIso_unit_boundedConstructibleUpperStarLowerStarAdjunction ℓ f
  unfold properUnitClass
  infer_instance

/-- If the proper support map is a universal homeomorphism, pushforward gives an
isomorphism between the compactly supported units. -/
theorem isIso_properSupportComparison (r : W ⟶ X) (f : X ⟶ Y) [IsProper r.left]
    [IsUniversalHomeomorphism r.left] : IsIso (properSupportComparison ℓ r f) := by
  have := isIso_properUnitClass_of_universalHomeomorphism ℓ r
  unfold properSupportComparison
  infer_instance

private theorem borelMoore_pushforward_eq (r : W ⟶ X) [IsProper r.left]
    (α : BorelMooreSection ℓ W) :
    BorelMooreSection.pushforward r α =
      properUnitClass ℓ r ≫ supportedTranspose ℓ r (α ≫ (dualizingComplexComp ℓ r).inv) := by
  simp only [BorelMooreSection.pushforward, properUnitClass, supportedTranspose,
    Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [NatTrans.naturality_assoc]

set_option maxHeartbeats 600000 in
/-- Proper pushforward of transposed supported classes agrees with proper pushforward
of the associated Borel–Moore sections. -/
theorem borelMooreOfSupportedTranspose_pushforward (r : W ⟶ X) (f : X ⟶ Y)
    [IsProper r.left] (ξ : (P (r ≫ f)).obj (𝟙_ (D W)) ⟶ dualizingComplex' ℓ Y) :
    borelMooreOfSupportedTranspose ℓ f (properSupportComparison ℓ r f ≫ ξ) =
      BorelMooreSection.pushforward r (borelMooreOfSupportedTranspose ℓ (r ≫ f) ξ) := by
  rw [borelMoore_pushforward_eq]
  exact supportedPushforward_aux (C₁ := D W) (C₂ := D X) (C₃ := D Y)
    (U := 𝟙_ (D W)) (V := 𝟙_ (D X)) (adjR r) (adjR f) (adjR (r ≫ f)) (Pcomp r f)
    (dualizingComplexComp ℓ r) (dualizingComplexComp ℓ f) (dualizingComplexComp ℓ (r ≫ f))
    (lowerShriekComp_dualizingComplexComp_counit_aux (adjR r) (adjR f) (adjR (r ≫ f))
      (Pcomp r f) (dualizingComplexComp ℓ r) (dualizingComplexComp ℓ f)
      (dualizingComplexComp ℓ (r ≫ f)) (dualizingComplexComp_inv_comp r f))
    (properUnitClass ℓ r) ξ

private theorem borelMooreOfSupportedTranspose_nsmul (f : X ⟶ Y)
    (ξ : (P f).obj (𝟙_ (D X)) ⟶ dualizingComplex' ℓ Y) (n : ℕ) :
    borelMooreOfSupportedTranspose ℓ f (n • ξ) = n • borelMooreOfSupportedTranspose ℓ f ξ := by
  let e := (adjR f).homAddEquiv (𝟙_ (D X)) (dualizingComplex' ℓ Y)
  change e (n • ξ) ≫ (dualizingComplexComp ℓ f).hom =
    n • (e ξ ≫ (dualizingComplexComp ℓ f).hom)
  rw [map_nsmul, Preadditive.nsmul_comp]

end Pushforward

section Reduction

variable {X Y X' Y' : Over (Spec (.of k))}
  [QuasiCompact X.hom] [IsProper X.hom] [QuasiCompact X'.hom] [IsProper X'.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]

/-- On a proper support with a surjective rational point, an integral equality
with a multiple of the point integral gives the same multiple of the pushed class. -/
theorem supportedTranspose_eq_nsmul_pushforward
    (f : X ⟶ Y) (b : RationalPoint X) (hb : Set.range b.left.base = Set.univ)
    (ξ : (P f).obj (𝟙_ (D X)) ⟶ dualizingComplex' ℓ Y)
    (ζ : (P (b ≫ f)).obj (𝟙_ (D (point k))) ⟶ dualizingComplex' ℓ Y) (n : ℕ)
    (h : (borelMooreOfSupportedTranspose ℓ f ξ).integral =
      n • (borelMooreOfSupportedTranspose ℓ (b ≫ f) ζ).integral) :
    ξ = properSupportComparison ℓ b f ≫ (n • ζ) := by
  have hPush :
      (borelMooreOfSupportedTranspose ℓ f (properSupportComparison ℓ b f ≫ (n • ζ))).integral =
        n • (borelMooreOfSupportedTranspose ℓ (b ≫ f) ζ).integral := by
    rw [borelMooreOfSupportedTranspose_pushforward, BorelMooreSection.integral_pushforward,
      borelMooreOfSupportedTranspose_nsmul]
    exact map_nsmul (BorelMooreSection.integralAddMonoidHom ℓ (point k)) _ _
  apply ((adjR f).homEquiv _ _).injective
  rw [← cancel_mono (dualizingComplexComp ℓ f).hom]
  exact BorelMooreSection.integral_injective b hb (h.trans hPush.symm)

/-- Pulling a class back to another one-point support preserves its multiplicity
relative to the class on the reduced point. The coefficient comparison on the
ambient schemes is used on both supports. -/
theorem integral_supportedPullback_eq_nsmul_of_reduction
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (sq : IsPullback g' f' f g) (b : RationalPoint X) (hb : Set.range b.left.base = Set.univ)
    (b' : RationalPoint X') (sr : IsPullback (𝟙 (point k)) b' b g')
    (ξ : (P f).obj (𝟙_ (D X)) ⟶ dualizingComplex' ℓ Y)
    (ζ : (P (b ≫ f)).obj (𝟙_ (D (point k))) ⟶ dualizingComplex' ℓ Y)
    (ν : (L g).obj (dualizingComplex' ℓ Y) ⟶ dualizingComplex' ℓ Y') (n : ℕ)
    (h : (borelMooreOfSupportedTranspose ℓ f ξ).integral =
      n • (borelMooreOfSupportedTranspose ℓ (b ≫ f) ζ).integral) :
    (borelMooreOfSupportedTranspose ℓ f'
      (supportedClassPullback ℓ sq ξ ≫ ν)).integral =
      n • (borelMooreOfSupportedTranspose ℓ (b' ≫ f')
        (supportedClassPullback ℓ (sr.paste_vert sq) ζ ≫ ν)).integral := by
  have hClass : supportedClassPullback ℓ sq ξ ≫ ν =
      properSupportComparison ℓ b' f' ≫ (n • (supportedClassPullback ℓ (sr.paste_vert sq) ζ ≫ ν)) := by
    rw [supportedTranspose_eq_nsmul_pushforward ℓ f b hb ξ ζ n h,
      supportedClassPullback_properSupportComparison ℓ sr sq]
    simp only [Category.assoc, map_nsmul, Preadditive.nsmul_comp]
  rw [hClass,
    borelMooreOfSupportedTranspose_pushforward, BorelMooreSection.integral_pushforward,
    borelMooreOfSupportedTranspose_nsmul]
  exact map_nsmul (BorelMooreSection.integralAddMonoidHom ℓ (point k)) _ _

end Reduction

end Langlands.Henniart.Laumon
