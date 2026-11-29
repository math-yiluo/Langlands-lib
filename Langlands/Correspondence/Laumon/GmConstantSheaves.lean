import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.GmEndMonodromy

/-!
# Lisse sheaves on `𝔾_m` pulled back from the ground field

The geometric fundamental group acts trivially on the stalks of the pullback to `𝔾_m` of a
lisse sheaf on `Spec k`, and the local monodromy of this pullback at an end is the field
monodromy of the pullback to the punctured end trait.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Langlands.Henniart.LocalNumerical

variable (k : Type u) [Field k]

/-- The punctured end trait maps to `Spec k` through `𝔸¹`: `η_e → 𝔸¹ → Spec k` is the
structure morphism `puncturedEndToBase k e` of the end field. -/
theorem puncturedEndToLine_comp_structure (e : FourierEnd) :
    puncturedEndToLine k e ≫ (affineLine k ↘ Spec (.of k)) = puncturedEndToBase k e := by
  rw [puncturedEndToLine, Category.assoc, affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp,
    puncturedEndToBase, ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  simp

/-- The punctured end trait maps to `Spec k` through `𝔾_m`: `η_e → 𝔾_m → Spec k` is the
structure morphism `puncturedEndToBase k e` of the end field. -/
theorem puncturedEndToGm_comp_gmStructure (e : FourierEnd) :
    puncturedEndToGm k e ≫ gmStructure k = puncturedEndToBase k e := by
  rw [gmStructure, ← Category.assoc, puncturedEndToGm, IsOpenImmersion.lift_fac,
    puncturedEndToLine_comp_structure]

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The pullback of a lisse sheaf along a composite `f ≫ g = h` is the pullback along `h`. -/
def lisseUpperStarCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (hfg : f ≫ g = h) (G : ProEtale.LisseSheaf ℓ Z) :
    (G.upperStar ℓ g).upperStar ℓ f ≅ G.upperStar ℓ h :=
  (ObjectProperty.fullyFaithfulι _).preimageIso
    (((ProEtale.adicUpperStarComp ℓ f g).app G.obj).symm ≪≫
      (ProEtale.adicUpperStarCongr ℓ hfg).app G.obj)

/-- The geometric fundamental group acts trivially on the stalks of the pullback of a lisse sheaf
on `Spec k`: its image in `π₁(Spec k)` is trivial, and the monodromy of the pullback is the
monodromy of the image (`AlgebraicGeometry.ProEtale.isCompatible_universalLisseMonodromy`). -/
theorem rep_upperStar_gmStructure_of_mem_gmGeometricSubgroup {Ω : Type u} [Field Ω]
    (t : Spec (.of (AlgebraicClosure Ω)) ⟶ gmOpen k) (L : ProEtale.LisseSheaf ℓ (Spec (.of k)))
    {g : Aut (Scheme.FiniteEtale.fiber t)} (hg : g ∈ gmGeometricSubgroup k t)
    (v : ProEtale.LisseMonodromy.StalkSpace t (L.upperStar ℓ (gmStructure k))) :
    (ProEtale.universalLisseMonodromy ℓ (gmOpen k) Ω).rep t (L.upperStar ℓ (gmStructure k)) g v =
      v := by
  obtain ⟨w, rfl⟩ :=
    (ProEtale.LisseMonodromy.upperStarStalkLinearEquiv (gmStructure k) t L).surjective v
  have h1 : Aut.of (Scheme.FiniteEtale.pullbackPathIso (gmStructure k) g.asIso) = 1 := hg
  refine ((ProEtale.isCompatible_universalLisseMonodromy ℓ Ω (gmStructure k)).rep_apply g L
    w).symm.trans ?_
  exact (congrArg (fun a => ProEtale.LisseMonodromy.upperStarStalkLinearEquiv (gmStructure k) t L
    ((ProEtale.universalLisseMonodromy ℓ (Spec (.of k)) Ω).rep (t ≫ gmStructure k) L a w))
    h1).trans (congrArg (ProEtale.LisseMonodromy.upperStarStalkLinearEquiv (gmStructure k) t L)
      (LinearMap.congr_fun (map_one _) w))

/-- The local monodromy at `e` of the pullback to `𝔾_m` of a lisse sheaf `L` on `Spec k` is the
field monodromy of the pullback of `L` to the punctured end trait. -/
def fieldMonodromyEquivUpperStarGmStructure (e : FourierEnd)
    (L : ProEtale.LisseSheaf ℓ (Spec (.of k))) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        ((L.upperStar ℓ (gmStructure k)).upperStar ℓ (puncturedEndToGm k e)))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (L.upperStar ℓ (puncturedEndToBase k e))) :=
  FiniteRepresentation.equivOfIso ((fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).mapIso
    (lisseUpperStarCompIso ℓ (puncturedEndToGm k e) (gmStructure k)
      (puncturedEndToGm_comp_gmStructure k e) L))

end Langlands.Henniart.Laumon
