import Langlands.Ngo.Local.CentreAnnihilator
import Langlands.Ngo.Local.CentreCokernelProof
import Langlands.Ngo.Local.AuxiliaryImageDualProof

/-! # Dualizing the centre sequence and lifting inertia -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative
open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme.Diagonalizable
open scoped CategoryTheory.MonObj

universe u v t r

private theorem lift_iff {I W H : Type*} [Group I] [Group W] [Group H]
    (w : I →* W) (i : H →* W) (hi : Function.Injective i) :
    w.range ≤ i.range ↔ ∃! h : I →* H, i.comp h = w := by
  constructor
  · intro hw
    choose a ha using show ∀ x, ∃ y, i y = w x from fun x => hw ⟨x, rfl⟩
    let f : I →* H :=
      { toFun := a
        map_one' := hi (by rw [ha, map_one, map_one])
        map_mul' := fun x y => hi (by rw [ha, map_mul, map_mul, ha, ha]) }
    refine ⟨f, MonoidHom.ext ha, ?_⟩
    intro g hg
    exact MonoidHom.ext fun x => hi ((DFunLike.congr_fun hg x).trans (ha x).symm)
  · rintro ⟨h, rfl, _⟩ _ ⟨x, rfl⟩
    exact ⟨h x, rfl⟩

private theorem dual_kernel {M N Z : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z]
    (f : M →+ N) (c : Z →+ M) (hc : ∀ m, f m = 0 ↔ ∃ z, c z = m)
    (A : CommRingCat.{v}) (U : Over (Spec A)) (x : U ⟶ (groupScheme A M).X) :
    x ≫ (restrictMap A c).hom.hom = 1 ↔
      ∃! y : U ⟶ (groupScheme A f.range).X, y ≫ (restrictMap A f.rangeRestrict).hom.hom = x := by
  let κ := characterPointsEquiv A M U x
  let E := characterPointsEquiv A f.range U
  have hx : x ≫ (restrictMap A c).hom.hom = 1 ↔ ∀ m ∈ f.ker, κ (ofAdd m) = 1 := by
    rw [← (characterPointsEquiv A Z U).injective.eq_iff, map_one]
    constructor
    · intro h m hm
      obtain ⟨z, rfl⟩ := (hc m).mp hm
      exact (pointsEquiv_restrictMap A c x z).symm.trans (DFunLike.congr_fun h (ofAdd z))
    · intro h
      apply MonoidHom.ext
      intro z
      exact (pointsEquiv_restrictMap A c x z.toAdd).trans (h _ ((hc _).mpr ⟨_, rfl⟩))
  have hy (y : U ⟶ (groupScheme A f.range).X) :
      y ≫ (restrictMap A f.rangeRestrict).hom.hom = x ↔
      (E y).comp f.rangeRestrict.toMultiplicative = κ := by
    rw [← (characterPointsEquiv A M U).injective.eq_iff]
    have he : characterPointsEquiv A M U (y ≫ (restrictMap A f.rangeRestrict).hom.hom) =
        (E y).comp f.rangeRestrict.toMultiplicative :=
      MonoidHom.ext fun m => pointsEquiv_restrictMap A f.rangeRestrict y m.toAdd
    rw [he]
  rw [hx, (imageDual f).2.1 _ κ]
  constructor
  · rintro ⟨χ, hχ, hu⟩
    refine ⟨E.symm χ, (hy _).mpr (by rw [E.apply_symm_apply, hχ]), ?_⟩
    exact fun y h => E.injective ((hu _ ((hy y).mp h)).trans (E.apply_symm_apply χ).symm)
  · rintro ⟨y, h, hu⟩
    refine ⟨E y, (hy y).mp h, ?_⟩
    intro χ hχ
    exact (E.apply_symm_apply χ).symm.trans
      (congrArg E (hu _ ((hy _).mpr (by rw [E.apply_symm_apply, hχ]))))

theorem centreAnnihilator : CentreAnnihilatorStatement.{u,v,t,r} := by
  intro D I _ w
  constructor
  · intro κ
    rw [((auxiliaryImageDual.{u,v,t,0,0,0,0,0} D).1 w).2.1 κ]
    rw [← lift_iff w (kappaWeyl D κ) (weylInclusion_injective (kappaRootSubdatum D κ)),
      kappaWeyl_range]
    rfl
  intro K L _ _ _ _ _ _ _ c ζ σ hζ hσ s hs hn
  obtain ⟨j, ⟨hj, _⟩, _⟩ := (centreCokernel c ζ σ hζ hσ D w s hs hn).2
  obtain ⟨f, hf, _⟩ := existsUnique_tameQuotient D hζ hσ hs hn
  refine ⟨j, ⟨fun g hg => (hj g hg).1, ?_⟩, ?_⟩
  · intro A i p z
    refine ⟨isClosedImmersion_restrictMap A _ (AddMonoidHom.rangeRestrict_surjective _),
      ?_, ?_⟩
    · dsimp only [i, p]
      rw [restrictMap_comp]
      rfl
    · apply dual_kernel
      intro m
      change coinvariantMap D w m = 0 ↔ _
      rw [tameCentre_image D hζ hs hn hf]
      constructor
      · rintro ⟨χ, hχ⟩
        exact ⟨Additive.ofMul (diagonalComponentProjection K (D.X ⧸ Q D) χ),
          congrArg toAdd (((hj f hf).2 χ).trans hχ)⟩
      · rintro ⟨b, hb⟩
        obtain ⟨χ, hχ⟩ := diagonalComponentProjection_surjective b.toMul
        exact ⟨χ, ((hj f hf).2 χ).symm.trans
          ((congrArg (centreToCoinvariants D w j) hχ).trans (congrArg ofAdd hb))⟩
  · intro j' hj'
    apply MulEquiv.ext
    intro b
    obtain ⟨χ, rfl⟩ := diagonalComponentProjection_surjective b
    exact toAdd.injective (Subtype.ext (congrArg toAdd
      ((hj'.1 f hf χ).trans ((hj f hf).1 χ).symm)))

end Langlands.Ngo.Local
