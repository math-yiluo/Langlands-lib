import Mathlib.CategoryTheory.Galois.Topology

/-!
# Retractions of automorphism groups of fibre functors from an equivalence on a subcategory

Let `F : D ⥤ FintypeCat` and `F' : C ⥤ FintypeCat` be functors, `Φ : D ⥤ C` a functor and
`c : Φ ⋙ F' ≅ F`. Whiskering with `Φ` and conjugating by `c` gives a homomorphism
`ρ : Aut F' →* Aut F` (`autTransport`). If `P` is a property of objects of `D` such that `Φ`
restricted to the full subcategory of `P` is an equivalence onto `C`, then `ρ` has a retraction
`r : Aut F →* Aut F'` (`autRetraction`): an automorphism `g` of `F` restricts to an automorphism
of the fibre functor on the full subcategory of `P`, which is identified with the fibre functor
`F'` on `C` through the equivalence. It is characterised by: `r g = σ` exactly when `g` and
`ρ σ` agree on the fibres of all objects with `P` (`autRetraction_eq_iff`). Its kernel consists
of the automorphisms acting trivially on these fibres, and it is continuous
(`continuous_autRetraction`) for the topologies that `Mathlib.CategoryTheory.Galois.Topology`
puts on `Aut F` and `Aut F'`, induced from the products of the discrete groups `Aut (F.obj X)` and
`Aut (F'.obj Y)`. The categories `C` and `D` are arbitrary: no Galois category or fibre functor
structure is assumed anywhere in this module.
-/

universe w u₁ v₁ u₂ v₂

open CategoryTheory Functor

namespace Langlands.CategoryTheory.Galois

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (F : D ⥤ FintypeCat.{w}) (F' : C ⥤ FintypeCat.{w}) (Φ : D ⥤ C) (c : Φ ⋙ F' ≅ F)

/-- The homomorphism `Aut F' →* Aut F` induced by a functor `Φ : D ⥤ C` and an isomorphism
`c : Φ ⋙ F' ≅ F`: whiskering with `Φ` followed by conjugation with `c`. -/
def autTransport : Aut F' →* Aut F :=
  (Aut.autMulEquivOfIso c).toMonoidHom.comp (((whiskeringLeft _ _ _).obj Φ).mapAut F')

lemma autTransport_hom_app (σ : Aut F') (X : D) :
    (autTransport F F' Φ c σ).asIso.hom.app X =
      c.inv.app X ≫ σ.asIso.hom.app (Φ.obj X) ≫ c.hom.app X :=
  rfl

/-- The action of `ρ σ` on the fibre of `X` is the action of `σ` on the fibre of `Φ X`,
conjugated by `c`. -/
lemma autTransport_smul (σ : Aut F') (X : D) (x : F.obj X) :
    autTransport F F' Φ c σ • x =
      c.hom.app X (σ • (show F'.obj (Φ.obj X) from c.inv.app X x)) :=
  rfl

/-- `ρ σ` acts trivially on the fibre of `X` exactly when `σ` acts trivially on the fibre of
`Φ X`. -/
theorem autTransport_smul_eq_self_iff (σ : Aut F') (X : D) :
    (∀ x : F.obj X, autTransport F F' Φ c σ • x = x) ↔ ∀ y : F'.obj (Φ.obj X), σ • y = y := by
  have hinv (y : F'.obj (Φ.obj X)) : c.inv.app X (c.hom.app X y) = y :=
    ConcreteCategory.congr_hom (c.hom_inv_id_app X) y
  have hhom (x : F.obj X) : c.hom.app X (c.inv.app X x) = x :=
    ConcreteCategory.congr_hom (c.inv_hom_id_app X) x
  constructor
  · intro h y
    have h1 := h (c.hom.app X y)
    rw [autTransport_smul, hinv] at h1
    have h2 := congrArg (c.inv.app X) h1
    rwa [hinv, hinv] at h2
  · intro h x
    rw [autTransport_smul, h, hhom]

variable (P : ObjectProperty D) [(P.ι ⋙ Φ).IsEquivalence]

/-- Whiskering with the equivalence `P.ι ⋙ Φ` is fully faithful. -/
noncomputable def whiskeringLeftFullyFaithful :
    ((whiskeringLeft P.FullSubcategory C FintypeCat.{w}).obj (P.ι ⋙ Φ)).FullyFaithful :=
  (Equivalence.congrLeft (E := FintypeCat.{w}) (P.ι ⋙ Φ).asEquivalence.symm).fullyFaithfulFunctor

/-- The comparison `P.ι ⋙ F ≅ (P.ι ⋙ Φ) ⋙ F'` on the full subcategory of `P`. -/
def subcategoryFiberIso : P.ι ⋙ F ≅ (P.ι ⋙ Φ) ⋙ F' :=
  isoWhiskerLeft P.ι c.symm ≪≫ (Functor.associator _ _ _).symm

/-- **The retraction** `Aut F →* Aut F'` attached to a property `P` of objects of `D` on whose
full subcategory `Φ` is an equivalence: restrict an automorphism of `F` to the full subcategory
of `P`, transport it along `c` to an automorphism of `(P.ι ⋙ Φ) ⋙ F'`, and descend it to `F'`
along the equivalence. -/
noncomputable def autRetraction : Aut F →* Aut F' :=
  ((whiskeringLeftFullyFaithful Φ P).autMulEquivOfFullyFaithful F').symm.toMonoidHom.comp
    ((Aut.autMulEquivOfIso (subcategoryFiberIso F F' Φ c P)).toMonoidHom.comp
      (((whiskeringLeft _ _ _).obj P.ι).mapAut F))

/-- The retraction in terms of the subcategory: `r g = σ` exactly when, for every object `X` with
`P`, the component of `σ` at `Φ.obj X` is `c.hom.app X ≫ g.asIso.hom.app X ≫ c.inv.app X`. In
function notation this composite is `c_X⁻¹ ∘ g_X ∘ c_X`, where `c_X = c.hom.app X` maps
`F' (Φ X)` to `F X`. -/
theorem autRetraction_eq_iff_hom_app (g : Aut F) (σ : Aut F') :
    autRetraction F F' Φ c P g = σ ↔
      ∀ X, P X → c.hom.app X ≫ g.asIso.hom.app X ≫ c.inv.app X = σ.asIso.hom.app (Φ.obj X) := by
  rw [autRetraction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq]
  constructor
  · intro h X hX
    have h' := congrArg (fun a : Aut ((P.ι ⋙ Φ) ⋙ F') => a.asIso.hom.app ⟨X, hX⟩) h
    change (𝟙 _ ≫ c.hom.app X) ≫ g.asIso.hom.app X ≫ (c.inv.app X ≫ 𝟙 _) =
      σ.asIso.hom.app (Φ.obj X) at h'
    simpa using h'
  · intro h
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    change (𝟙 _ ≫ c.hom.app Y.obj) ≫ g.asIso.hom.app Y.obj ≫ (c.inv.app Y.obj ≫ 𝟙 _) =
      σ.asIso.hom.app (Φ.obj Y.obj)
    simpa using h Y.obj Y.property

/-- **Characterisation of the retraction**: `r g = σ` exactly when `g` and `ρ σ` agree on the
fibres of all objects with `P`. -/
theorem autRetraction_eq_iff (g : Aut F) (σ : Aut F') :
    autRetraction F F' Φ c P g = σ ↔
      ∀ X, P X → g.asIso.hom.app X = (autTransport F F' Φ c σ).asIso.hom.app X := by
  rw [autRetraction_eq_iff_hom_app]
  refine forall_congr' fun X => imp_congr_right fun _ => ?_
  rw [autTransport_hom_app]
  constructor
  · intro h
    rw [← h]
    simp
  · intro h
    rw [h]
    simp

/-- The retraction is a retraction of `ρ = autTransport`. -/
theorem autRetraction_autTransport (σ : Aut F') :
    autRetraction F F' Φ c P (autTransport F F' Φ c σ) = σ :=
  (autRetraction_eq_iff F F' Φ c P _ σ).mpr fun _ _ => rfl

/-- The kernel of the retraction: the automorphisms acting trivially on the fibres of all
objects with `P`. -/
theorem autRetraction_eq_one_iff (g : Aut F) :
    autRetraction F F' Φ c P g = 1 ↔ ∀ X, P X → g.asIso.hom.app X = 𝟙 (F.obj X) := by
  rw [autRetraction_eq_iff, map_one]
  rfl

/-- Elements with the same action on the fibres of all objects with `P` have the same image under
the retraction. -/
theorem autRetraction_eq_of_hom_app_eq (g g' : Aut F)
    (h : ∀ X, P X → g.asIso.hom.app X = g'.asIso.hom.app X) :
    autRetraction F F' Φ c P g = autRetraction F F' Φ c P g' := by
  refine (autRetraction_eq_iff F F' Φ c P g _).mpr fun X hX => ?_
  rw [h X hX]
  exact ((autRetraction_eq_iff F F' Φ c P g' _).mp rfl) X hX

open PreGaloisCategory in
/-- The retraction is continuous: at an object `Y` of `C`, choose `X` with `P` and an isomorphism
`Φ X ≅ Y`; the component of `r g` at `Y` is a conjugate of the component of `g` at `X`. -/
theorem continuous_autRetraction : Continuous (autRetraction F F' Φ c P) := by
  rw [(autEmbedding_isClosedEmbedding F').isInducing.continuous_iff]
  refine continuous_pi fun Y => ?_
  let X := (P.ι ⋙ Φ).objPreimage Y
  let i : Φ.obj X.obj ≅ Y := (P.ι ⋙ Φ).objObjPreimageIso Y
  have hc : Continuous fun g : Aut F => autEmbedding F g X.obj :=
    (continuous_apply X.obj).comp (autEmbedding_isClosedEmbedding F).continuous
  refine ((continuous_of_discreteTopology (β := Aut (F'.obj Y))
    (f := fun a : Aut (F.obj X.obj) =>
      Aut.of ((F'.mapIso i).symm ≪≫ c.app X.obj ≪≫ a.asIso ≪≫ (c.app X.obj).symm ≪≫
        F'.mapIso i))).comp hc).congr fun g => ?_
  apply Aut.ext
  apply Iso.ext
  have h := (autRetraction_eq_iff_hom_app F F' Φ c P g _).mp rfl X.obj X.property
  have hn := (autRetraction F F' Φ c P g).asIso.hom.naturality i.hom
  change F'.map i.inv ≫ c.hom.app X.obj ≫ g.asIso.hom.app X.obj ≫ c.inv.app X.obj ≫
    F'.map i.hom = (autRetraction F F' Φ c P g).asIso.hom.app Y
  rw [show F'.map i.inv ≫ c.hom.app X.obj ≫ g.asIso.hom.app X.obj ≫ c.inv.app X.obj ≫
      F'.map i.hom = F'.map i.inv ≫ (c.hom.app X.obj ≫ g.asIso.hom.app X.obj ≫ c.inv.app X.obj) ≫
        F'.map i.hom by simp only [Category.assoc], h, ← hn, ← Category.assoc, ← F'.map_comp,
    i.inv_hom_id, F'.map_id, Category.id_comp]

end Langlands.CategoryTheory.Galois
