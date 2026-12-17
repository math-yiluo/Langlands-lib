import Langlands.Ngo.Local.PicardDual
import Langlands.Ngo.Local.CentreAnnihilatorProof
import Langlands.Ngo.Local.CoinvariantDualProof

/-! # Dualizing component quotients -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme.Diagonalizable
open Representation Multiplicative
open scoped CategoryTheory.MonObj

universe u v t z

section

variable {M N P T : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup T]

private theorem iso_of_same_kernel (a : M →+ N) (q : M →+ P)
    (ha : Function.Surjective a) (hq : Function.Surjective q)
    (hk : ∀ m, q m = 0 ↔ a m = 0) :
    ∃! e : N ≃+ P, e.toAddMonoidHom.comp a = q := by
  let b : {f : M →+ P // a.ker ≤ f.ker} := ⟨q, fun m h => (hk m).mpr h⟩
  let f := a.liftOfSurjective ha b
  have hf (m) : f (a m) = q m := a.liftOfRightInverse_comp_apply _ _ b m
  have hi : Function.Injective f := by
    intro x y h
    obtain ⟨x, rfl⟩ := ha x
    obtain ⟨y, rfl⟩ := ha y
    rw [hf, hf] at h
    rw [← sub_eq_zero, ← map_sub, ← hk, map_sub, sub_eq_zero]
    exact h
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨a x, hf x⟩
  refine ⟨AddEquiv.ofBijective f ⟨hi, hs⟩, AddMonoidHom.ext hf, ?_⟩
  intro e he
  apply AddEquiv.ext
  intro x
  obtain ⟨m, rfl⟩ := ha x
  exact (DFunLike.congr_fun he m).trans (hf m).symm

private theorem restrict_id (A : CommRingCat.{v}) (M : Type v) [AddCommGroup M] :
    restrictMap A (AddMonoidHom.id M) = 𝟙 _ := by
  apply Grp.hom_ext
  change (restrictMap A (AddMonoidHom.id M)).hom.hom = 𝟙 (groupScheme A M).X
  rw [← Category.id_comp (restrictMap A (AddMonoidHom.id M)).hom.hom]
  apply (characterPointsEquiv A M _).injective
  apply MonoidHom.ext
  intro m
  exact pointsEquiv_restrictMap A (AddMonoidHom.id M) (𝟙 _) m.toAdd

private theorem restrict_iso (A : CommRingCat.{v}) (q : M →+ P) (hq : Function.Bijective q) :
    IsIso (restrictMap A q) := by
  let e := AddEquiv.ofBijective q hq
  refine ⟨restrictMap A e.symm.toAddMonoidHom, ?_, ?_⟩
  · rw [restrictMap_comp, show q.comp e.symm.toAddMonoidHom = AddMonoidHom.id P from
      AddMonoidHom.ext e.apply_symm_apply, restrict_id]
  · rw [restrictMap_comp, show e.symm.toAddMonoidHom.comp q = AddMonoidHom.id M from
      AddMonoidHom.ext e.symm_apply_apply, restrict_id]

private theorem neutral_lift {I : Type t} [Group I] (ρ : Representation ℤ I M)
    (q : ρ.Coinvariants →+ P) (hq : Function.Bijective q) (A : CommRingCat.{v})
    (U : Over (Spec A)) (x : U ⟶ (groupScheme A M).X) :
    (∀ i : I, x ≫ (restrictMap A (ρ i).toAddMonoidHom).hom.hom = x) ↔
      ∃! y : U ⟶ (groupScheme A P).X,
        y ≫ (restrictMap A (q.comp (Coinvariants.mk ρ).toAddMonoidHom)).hom.hom = x := by
  let _ := restrict_iso A q hq
  let e := asIso (restrictMap A q).hom.hom
  rw [(coinvariantDual ρ A).2.1 U x, ← restrictMap_comp]
  symm
  apply (Iso.homCongr (Iso.refl U) e).existsUnique_congr
  intro y
  change y ≫ ((restrictMap A q).hom.hom ≫ _) = x ↔
    (𝟙 U ≫ y ≫ (restrictMap A q).hom.hom) ≫ _ = x
  simp only [Category.id_comp, Category.assoc]

private theorem transfer_character {K : Type z} [Field K]
    (a : M →+ N) (π : M →+ P) (e : N ≃+ P) (he : e.toAddMonoidHom.comp a = π)
    (κ : Multiplicative M →* Kˣ) :
    (∃! χ : Multiplicative P →* Kˣ, χ.comp π.toMultiplicative = κ) ↔
      ∃! χ : Multiplicative N →* Kˣ, χ.comp a.toMultiplicative = κ := by
  let E := AddEquiv.toMultiplicative e
  let F : (Multiplicative P →* Kˣ) ≃ (Multiplicative N →* Kˣ) :=
    { toFun := fun χ => χ.comp E.toMonoidHom
      invFun := fun χ => χ.comp E.symm.toMonoidHom
      left_inv := fun χ => MonoidHom.ext fun m => congrArg χ (E.apply_symm_apply m)
      right_inv := fun χ => MonoidHom.ext fun m => congrArg χ (E.symm_apply_apply m) }
  subst π
  exact F.existsUnique_congr (fun _ => Iff.rfl)

private theorem annihilator_lift (g : M →+ P) (c : T →+ M) (hg : Function.Surjective g)
    (hc : ∀ m, g m = 0 ↔ ∃ t, c t = m)
    (A : CommRingCat.{v}) (U : Over (Spec A)) (x : U ⟶ (groupScheme A M).X) :
    x ≫ (restrictMap A c).hom.hom = 1 ↔
      ∃! y : U ⟶ (groupScheme A P).X, y ≫ (restrictMap A g).hom.hom = x := by
  let κ := characterPointsEquiv A M U x
  rw [← (characterPointsEquiv A T U).injective.eq_iff, map_one]
  constructor
  · intro hx
    let b : {f : M →+ Additive (Γ(U.left, ⊤))ˣ // g.ker ≤ f.ker} :=
      ⟨κ.toAdditiveRight, by
        intro m hm
        obtain ⟨t, rfl⟩ := (hc m).mp hm
        exact congrArg Additive.ofMul ((pointsEquiv_restrictMap A c x t).symm.trans
          (DFunLike.congr_fun hx (ofAdd t)))⟩
    let χ := (g.liftOfSurjective hg b).toMultiplicativeLeft
    let y := (characterPointsEquiv A P U).symm χ
    have hy : y ≫ (restrictMap A g).hom.hom = x := by
      apply (characterPointsEquiv A M U).injective
      apply MonoidHom.ext
      intro m
      refine (pointsEquiv_restrictMap A g y m.toAdd).trans ?_
      refine (DFunLike.congr_fun ((characterPointsEquiv A P U).apply_symm_apply χ)
        (ofAdd (g m.toAdd))).trans ?_
      exact congrArg Additive.toMul (g.liftOfRightInverse_comp_apply _ _ b m.toAdd)
    have h := isClosedImmersion_restrictMap A g hg
    have : Mono (restrictMap A g).hom.hom := Over.mono_of_mono_left _
    exact ⟨y, hy, fun z hz => (cancel_mono _).mp (hz.trans hy.symm)⟩
  · rintro ⟨y, rfl, _⟩
    apply MonoidHom.ext
    intro t
    refine (pointsEquiv_restrictMap A c _ t.toAdd).trans ?_
    refine (pointsEquiv_restrictMap A g y (c t.toAdd)).trans ?_
    rw [(hc _).mpr ⟨_, rfl⟩, ofAdd_zero]
    exact map_one (characterPointsEquiv A P U y)

end

theorem picardDual : PicardDualStatement.{u,v,t,z} := by
  intro D I _ w ρ M p
  have hp : Function.Surjective p := Coinvariants.mk_surjective ρ
  constructor
  · intro P₀ _ q₀ hq₀ A i₀
    exact ⟨restrict_iso A q₀ hq₀, isClosedImmersion_restrictMap A _ (hq₀.2.comp hp),
      neutral_lift ρ q₀ hq₀ A⟩
  intro P _ q hq hk π
  let a := (coinvariantMap D w).toAddMonoidHom.rangeRestrict
  have ha : Function.Surjective a := AddMonoidHom.rangeRestrict_surjective _
  have hka (m) : q m = 0 ↔ a m = 0 := by rw [hk, Subtype.ext_iff]; rfl
  obtain ⟨e, he, hu⟩ := iso_of_same_kernel a q ha hq hka
  have heπ : e.toAddMonoidHom.comp (auxiliaryProjection D w) = π :=
    congrArg (fun f : M →+ P => f.comp p) he
  refine ⟨e, ⟨he, ?_, ?_, ?_, ?_⟩, fun e' he' => hu e' he'.1⟩
  · intro A i
    refine ⟨restrict_iso A _ e.bijective, isClosedImmersion_restrictMap A _ (hq.comp hp), ?_⟩
    rw [restrictMap_comp]
    exact congrArg (restrictMap A) heπ
  · intro K _ _ κ
    rw [transfer_character _ _ e heπ κ]
    exact (auxiliaryImageDual.{u,v,t,z,0,0,0,0} D).1 w |>.2.1 κ
  · intro κ
    rw [transfer_character _ _ e heπ κ]
    exact (centreAnnihilator.{u,v,t,0} D w).1 κ
  · intro P₀ T _ _ q₀ g c _ hg hc A j
    have hgs : Function.Surjective g := by
      intro x
      obtain ⟨m, rfl⟩ := hq x
      exact ⟨q₀ m, DFunLike.congr_fun hg m⟩
    refine ⟨isClosedImmersion_restrictMap A _ hgs, ?_, annihilator_lift g c hgs hc A⟩
    dsimp only [j, π]
    rw [restrictMap_comp, ← AddMonoidHom.comp_assoc, hg]

end Langlands.Ngo.Local
