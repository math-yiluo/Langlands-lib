import Langlands.Correspondence.Laumon.ArithmeticKummerProjector
import Langlands.Correspondence.Laumon.CondensedCharacterSplit

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Obj

namespace Langlands.Henniart.Laumon

variable {Y : Scheme.{u}} {n : ℕ} [NeZero n] {f ζ : Γ(Y, ⊤)} (hζ : ζ ^ n = 1)

theorem kummerCoverTranslation_zero :
    kummerCoverTranslation (f := f) hζ 0 = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Scheme.kummerVadd ζ hζ (f := f) (0 : ZMod n).val = 𝟙 _
  rw [ZMod.val_zero, Scheme.kummerVadd_zero]

/-- The translations act by automorphisms of the Kummer cover over its base. -/
def kummerCoverAction : Multiplicative (ZMod n) →* Aut (kummerCoverOver Y n f) where
  toFun a := Aut.of
    { hom := kummerCoverTranslation hζ a.toAdd
      inv := kummerCoverTranslation hζ (-a.toAdd)
      hom_inv_id := by
        rw [← kummerCoverTranslation_add, add_neg_cancel, kummerCoverTranslation_zero]
      inv_hom_id := by
        rw [← kummerCoverTranslation_add, neg_add_cancel, kummerCoverTranslation_zero] }
  map_one' := by
    apply Aut.isoEquiv.injective
    apply Iso.ext
    exact kummerCoverTranslation_zero hζ
  map_mul' a b := by
    apply Aut.isoEquiv.injective
    apply Iso.ext
    change kummerCoverTranslation hζ (a.toAdd + b.toAdd) =
      kummerCoverTranslation hζ b.toAdd ≫ kummerCoverTranslation hζ a.toAdd
    rw [add_comm, kummerCoverTranslation_add]

@[simp]
theorem kummerCoverAction_hom (a : ZMod n) :
    (kummerCoverAction (f := f) hζ (Multiplicative.ofAdd a)).asIso.hom =
      kummerCoverTranslation hζ a :=
  rfl

section Split

variable [ConnectedSpace Y] (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (hprim : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)

private def kummerGraph (a : ZMod n) :
    Y.kummerCover n f ⟶ pullback (Y.kummerCoverπ n f) (Y.kummerCoverπ n f) :=
  pullback.lift (Scheme.kummerVadd ζ hζ a.val) (𝟙 _) (by
    rw [Scheme.kummerVadd_comp_π, Category.id_comp])

include hn hf s hprim in
/-- Pulling the root cover back to itself gives a coproduct of its translated sheets. -/
theorem kummerCover_split :
    Nonempty (IsColimit (Cofan.mk (pullback (Y.kummerCoverπ n f) (Y.kummerCoverπ n f))
      (kummerGraph (f := f) hζ))) := by
  let t := Scheme.EtaleTorsor.kummer ζ hζ hn hf s hprim
  let d := Sigma.desc (fun m : ULift.{u + 1} (ZMod n) ↦ kummerGraph (f := f) hζ m.down)
  let : IsIso d := t.isIso_sigmaDesc
  refine ⟨Cofan.IsColimit.mk _
    (fun v ↦ inv d ≫ Sigma.desc (fun m : ULift.{u + 1} (ZMod n) ↦ v.inj m.down)) ?_ ?_⟩
  · intro v j
    have hj : Sigma.ι (fun _ : ULift.{u + 1} (ZMod n) ↦ Y.kummerCover n f) (.up j) ≫ d =
        kummerGraph hζ j :=
      Sigma.ι_comp_desc _ _
    change kummerGraph hζ j ≫ _ = _
    rw [← hj, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]
  · intro v m hm
    apply (cancel_epi d).1
    apply Sigma.hom_ext
    intro a
    have ha : Sigma.ι (fun _ : ULift.{u + 1} (ZMod n) ↦ Y.kummerCover n f) a ≫ d =
        kummerGraph hζ a.down :=
      Sigma.ι_comp_desc _ _
    rw [← Category.assoc, ha, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]
    exact hm a.down

include hn hf s hprim in
/-- Translations are transitive between geometric points over the same base point. -/
theorem kummerCover_exists_translation {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (a b : Spec (.of Ω') ⟶ Y.kummerCover n f)
    (h : a ≫ Y.kummerCoverπ n f = b ≫ Y.kummerCoverπ n f) :
    ∃ i : ZMod n,
      a = b ≫ (kummerCoverAction (f := f) hζ (Multiplicative.ofAdd i)).asIso.hom.left := by
  let t := Scheme.EtaleTorsor.kummer ζ hζ hn hf s hprim
  let v := b ≫ Y.kummerCoverπ n f
  let a' : (Scheme.FiniteEtale.fiber v).obj t.toFiniteEtale := Over.homMk a h
  let b' : (Scheme.FiniteEtale.fiber v).obj t.toFiniteEtale := Over.homMk b rfl
  obtain ⟨m, hm⟩ := t.exists_fiber_map_vaddHom v b' a'
  refine ⟨m.down, ?_⟩
  have he := congrArg (fun z : (Scheme.FiniteEtale.fiber v).obj t.toFiniteEtale ↦ z.left) hm
  exact he.symm

end Split

section SplitAdjoint

variable [ConnectedSpace Y] (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (hprim : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)

include hn hf s hprim in
/-- The adjoint of the Kummer image inclusion is invertible on the root cover. -/
theorem condensedKummerLine_coverAdjoint_isIso (ℓ : ℕ) [Fact ℓ.Prime]
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    IsIso ((CondensedRing.upperStar (Profinite.padicAlgClRingObj.{u} ℓ)
      (Y.kummerCoverπ n f)).map (image.ι (condensedKummerProjector (f := f) hζ ℓ χ).asHom) ≫
      (CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj.{u} ℓ)
        (Y.kummerCoverπ n f)).counit.app (condensedUnit (Profinite.padicAlgClRingObj.{u} ℓ) _)) := by
  let : Etale (Y.kummerCoverπ n f) := (Scheme.kummerFiniteEtale hn hf).obj.prop
  exact isIso_character_coverAdjoint (Profinite.padicAlgClRingObj.{u} ℓ) (Y.kummerCoverπ n f) (ZMod n)
    (kummerCoverAction hζ) (condensedKummerCharacter ℓ χ)
    (isUnit_kummerCharacterOrder (n := n) ℓ) (kummerCover_split hζ hn hf s hprim)

end SplitAdjoint

end Langlands.Henniart.Laumon
