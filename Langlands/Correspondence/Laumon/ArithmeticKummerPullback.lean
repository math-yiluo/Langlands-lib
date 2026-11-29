import Langlands.Correspondence.Laumon.ArithmeticKummerEvaluation
import Langlands.Correspondence.Laumon.CondensedCharacterPullback
import Langlands.Correspondence.Laumon.KummerRootMaps
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory ProEtale ArtinSchreierTrace
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable {X Y : Scheme.{u}} {n : ℕ} [NeZero n] {f ζ : Γ(Y, ⊤)} (hζ : ζ ^ n = 1)
  (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local irreducible] CondensedRing.upperStar CondensedRing.lowerStar
  CondensedRing.upperStarLowerStarAdjunction

private def unliftIndex (n : ℕ) : ULift.{u} (ZMod n) →+ ZMod n where
  toFun a := a.down
  map_zero' := rfl
  map_add' _ _ := rfl

private def liftedKummerAction : Multiplicative (ULift.{u} (ZMod n)) →*
    Aut (kummerCoverOver Y n f) :=
  (kummerCoverAction hζ).comp (AddMonoidHom.toMultiplicative (unliftIndex n))

private abbrev liftedKummerCharacter (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    AddChar (ULift.{u} (ZMod n)) (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :=
  (condensedKummerCharacter ℓ χ).compAddMonoidHom (unliftIndex n)

private theorem liftedKummerProjector_eq (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    condensedProjector 𝐐[ℓ] (ULift.{u} (ZMod n)) (kummerCoverOver Y n f)
        (fun a ↦ (liftedKummerAction hζ (Multiplicative.ofAdd a)).asIso.hom)
        (liftedKummerCharacter.{u} ℓ χ) =
      condensedKummerProjector (f := f) hζ ℓ χ := by
  classical
  unfold condensedKummerProjector condensedProjector
  rw [Fintype.card_ulift]
  exact Fintype.sum_equiv (Equiv.ulift : ULift.{u} (ZMod n) ≃ ZMod n) _ _ (fun _ ↦ rfl)

private theorem pointRingHom_comp {Ω : Type u} [Field Ω] (g : X ⟶ Y)
    (s : Spec (.of Ω) ⟶ X) :
    Scheme.pointRingHom (s ≫ g) = g.appTop ≫ Scheme.pointRingHom s := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc, Category.assoc,
    Scheme.toSpecΓ_naturality]

/-- The base-change root map regarded over the original base. -/
def kummerBaseChangeRoot (g : X ⟶ Y) :
    Over.mk (X.kummerCoverπ n (g.appTop f) ≫ g) ⟶ kummerCoverOver Y n f :=
  Over.homMk (Scheme.kummerCoverMap g n f) (Scheme.kummerCoverMap_comp_π g n f)

private theorem kummerBaseChangeRoot_equiv (g : X ⟶ Y) (hζ' : g.appTop ζ ^ n = 1)
    (a : ULift.{u} (ZMod n)) :
    (Over.map g).map ((liftedKummerAction (f := g.appTop f) hζ'
        (Multiplicative.ofAdd a)).asIso.hom) ≫ kummerBaseChangeRoot (f := f) (n := n) g =
      kummerBaseChangeRoot g ≫ kummerCoverTranslation hζ a.down := by
  apply Over.OverMorphism.ext
  exact Scheme.kummerVadd_comp_kummerCoverMap g ζ hζ hζ' a.down.val

section Recognition

variable [ConnectedSpace Y] (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (hprim : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)

include hn hf s hprim in
private theorem isIso_kummerCover_adjoint_over (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    IsIso ((CondensedRing.upperStar 𝐐[ℓ] (kummerCoverOver Y n f).hom).map
      (image.ι (condensedKummerProjector (f := f) hζ ℓ χ).asHom) ≫
      (CondensedRing.upperStarLowerStarAdjunction 𝐐[ℓ] (kummerCoverOver Y n f).hom).counit.app
        (condensedUnit 𝐐[ℓ] (kummerCoverOver Y n f).left)) := by
  let Q := kummerCoverOver Y n f
  let : Etale Q.hom := (Scheme.kummerFiniteEtale hn hf).obj.prop
  exact isIso_character_coverAdjoint_over 𝐐[ℓ] Q (ZMod n)
    (kummerCoverAction hζ) (condensedKummerCharacter ℓ χ)
    (isUnit_kummerCharacterOrder (n := n) ℓ) (kummerCover_split hζ hn hf s hprim)

include hn hf s hprim in
private theorem nonempty_iso_of_liftedKummerEigenmap (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    {M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj 𝐐[ℓ] Y)}
    (i : M ⟶ (CondensedRing.lowerStar 𝐐[ℓ] (kummerCoverOver Y n f).hom).obj
      (condensedUnit 𝐐[ℓ] (kummerCoverOver Y n f).left))
    (hi : CondensedEigenmap 𝐐[ℓ] (kummerCoverOver Y n f) (ULift.{u} (ZMod n))
      (liftedKummerAction hζ) (liftedKummerCharacter.{u} ℓ χ) i) :
    Nonempty (M ≅ condensedKummerLine (f := f) hζ ℓ χ) := by
  let Q := kummerCoverOver Y n f
  let G := ULift.{u} (ZMod n)
  let σ := liftedKummerAction (f := f) hζ
  let : IsFinite Q.hom := (Scheme.kummerFiniteEtale hn hf).property
  let : Etale Q.hom := (Scheme.kummerFiniteEtale hn hf).obj.prop
  have hs : Function.Surjective Q.hom.base :=
    (Scheme.EtaleTorsor.kummer ζ hζ hn hf s hprim).surjective.surj
  have hcard : IsUnit (Fintype.card G : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
    simpa only [G, Fintype.card_ulift] using isUnit_kummerCharacterOrder (n := n) ℓ
  have ht : ∀ (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω']
      (a b : Spec (.of Ω') ⟶ Q.left), a ≫ Q.hom = b ≫ Q.hom →
        ∃ c : G, a = b ≫ (σ (Multiplicative.ofAdd c)).asIso.hom.left := by
    intro Ω' _ _ a b h
    obtain ⟨j, hj⟩ := kummerCover_exists_translation hζ hn hf s hprim a b h
    exact ⟨.up j, hj⟩
  have h := isIso_condensedEigenmap_factor 𝐐[ℓ] Q hs G σ
    (liftedKummerCharacter.{u} ℓ χ) hcard ht i hi
  exact ⟨(@asIso _ _ _ _ _ h) ≪≫ eqToIso
    (congrArg (fun e ↦ image (End.asHom e)) (liftedKummerProjector_eq hζ ℓ χ))⟩

end Recognition

/-- Pulling back a Kummer line along a base map gives the Kummer line of the
pulled-back function. -/
theorem nonempty_iso_upperStar_condensedKummerLine [ConnectedSpace X] [ConnectedSpace Y]
    (g : X ⟶ Y) (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f)
    (hζ' : g.appTop ζ ^ n = 1) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X)
    (hprim : IsPrimitiveRoot ((Scheme.pointRingHom (s ≫ g)).hom ζ) n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((CondensedRing.upperStar 𝐐[ℓ] g).obj (condensedKummerLine (f := f) hζ ℓ χ) ≅
      condensedKummerLine (f := g.appTop f) hζ' ℓ χ) := by
  let P := kummerCoverOver X n (g.appTop f)
  let Q := kummerCoverOver Y n f
  let σ := liftedKummerAction (f := g.appTop f) hζ'
  let r := kummerBaseChangeRoot (n := n) (f := f) g
  let i := image.ι (condensedKummerProjector (f := f) hζ ℓ χ).asHom
  have hn' : IsUnit (n : Γ(X, ⊤)) := by
    rw [← map_natCast g.appTop.hom]
    exact hn.map g.appTop.hom
  have hprim' : IsPrimitiveRoot ((Scheme.pointRingHom s).hom (g.appTop ζ)) n := by
    simpa only [pointRingHom_comp g s, CommRingCat.hom_comp, RingHom.comp_apply] using! hprim
  have hi := condensedRootPullbackMap_eigenmap 𝐐[ℓ] g P r _ σ
    (liftedKummerCharacter.{u} ℓ χ) (fun a ↦ kummerCoverTranslation hζ a.down)
    (kummerBaseChangeRoot_equiv hζ g hζ') i
    (fun a ↦ condensedProjector_image_eigen 𝐐[ℓ] Q (ZMod n) (kummerCoverTranslation hζ)
      (kummerCoverTranslation_add hζ) (condensedKummerCharacter ℓ χ) a.down)
    (isIso_kummerCover_adjoint_over hζ ℓ hn hf (s ≫ g) hprim χ)
  exact nonempty_iso_of_liftedKummerEigenmap hζ' ℓ hn' (hf.map g.appTop.hom) s hprim' χ _ hi

private theorem nonempty_iso_derivedUpperStar_single (g : X ⟶ Y)
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj 𝐐[ℓ] Y))
    (N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj 𝐐[ℓ] X))
    (h : Nonempty ((CondensedRing.upperStar 𝐐[ℓ] g).obj M ≅ N)) :
    Nonempty ((CondensedRing.upperStar 𝐐[ℓ] g).leftDerivedFunctor.obj
      ((DerivedCategory.singleFunctor _ 0).obj M) ≅ (DerivedCategory.singleFunctor _ 0).obj N) := by
  obtain ⟨e⟩ := h
  exact ⟨(CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory 𝐐[ℓ] g).app _ ≪≫
    ((CondensedRing.upperStar 𝐐[ℓ] g).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e⟩

/-- Derived pullback of the degree-zero Kummer line is the degree-zero line
of the pulled-back function. -/
theorem nonempty_iso_derivedUpperStar_condensedKummerLine [ConnectedSpace X] [ConnectedSpace Y]
    (g : X ⟶ Y) (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f)
    (hζ' : g.appTop ζ ^ n = 1) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X)
    (hprim : IsPrimitiveRoot ((Scheme.pointRingHom (s ≫ g)).hom ζ) n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((CondensedRing.upperStar 𝐐[ℓ] g).leftDerivedFunctor.obj
      ((DerivedCategory.singleFunctor _ 0).obj (condensedKummerLine (f := f) hζ ℓ χ)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (condensedKummerLine (f := g.appTop f) hζ' ℓ χ)) :=
  nonempty_iso_derivedUpperStar_single ℓ g _ _
    (nonempty_iso_upperStar_condensedKummerLine hζ ℓ g hn hf hζ' s hprim χ)

end Langlands.Henniart.Laumon
