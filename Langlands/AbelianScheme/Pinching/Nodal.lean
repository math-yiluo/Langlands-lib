import Langlands.AbelianScheme.NodalPicardNormalizationMap
import Langlands.AbelianScheme.Pinching.Pullback

/-! # The pinching data of a nodal normalization -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme.NodalNormalization

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (D : NodalNormalization p)

/-- The pinching datum on the original nodal curve. -/
abbrev pinchingOverField : Pinching X D.branch where
  C := D.C
  π := D.ν
  T := Spec (.of k)
  σ := D.point
  glue := D.glue

theorem isPinching_overField : D.pinchingOverField.IsPinching := by
  intro U
  refine ⟨D.injective_app U, fun g hg ↦ D.exists_app_eq U g fun e h₀ h₁ ↦ ?_⟩
  have h : (⊤ : (Spec (.of k)).Opens) ≤ D.pinchingOverField.N e U := h₀
  have he := congrArg ((Spec (.of k)).presheaf.map (homOfLE h).op) (hg e)
  have hr (b : Bool) (hb : ⊤ ≤ D.point b e ⁻¹ᵁ D.ν (D.branch b e) ⁻¹ᵁ U) :
      D.pinchingOverField.ev b e U ≫ (Spec (.of k)).presheaf.map (homOfLE h).op =
        (D.point b e).appLE _ ⊤ hb :=
    (D.point b e).appLE_map (D.pinchingOverField.N_le b e U) (homOfLE h).op
  change (D.pinchingOverField.ev false e U ≫ (Spec (.of k)).presheaf.map (homOfLE h).op)
      (g (D.branch false e)) =
    (D.pinchingOverField.ev true e U ≫ (Spec (.of k)).presheaf.map (homOfLE h).op)
      (g (D.branch true e)) at he
  rwa [hr false h₀, hr true h₁] at he

variable (T : Over (Spec (.of k)))

/-- The branch section over `T` obtained by pulling back the rational branch point. -/
def branchSection (b : Bool) (e : Fin D.numNodes) :
    T.left ⟶ pullback (D.c (D.branch b e)) T.hom :=
  pullback.lift (T.hom ≫ D.point b e) (𝟙 _) (by simp [D.point_comp])

@[reassoc (attr := simp)]
theorem branchSection_fst (b : Bool) (e : Fin D.numNodes) :
    D.branchSection T b e ≫ pullback.fst _ _ = T.hom ≫ D.point b e :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem branchSection_snd (b : Bool) (e : Fin D.numNodes) :
    D.branchSection T b e ≫ pullback.snd _ _ = 𝟙 T.left :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem baseChange_fst (i : Fin D.numComponents) :
    D.baseChange i T ≫ pullback.fst _ _ = pullback.fst _ _ ≫ D.ν i := by
  simp [baseChange]

attribute [reassoc (attr := simp), simp] baseChange_snd

/-- The pinching datum on `X ×ₖ T`. -/
abbrev pinching : Pinching (pullback p T.hom) D.branch where
  C i := pullback (D.c i) T.hom
  π i := D.baseChange i T
  T := T.left
  σ := D.branchSection T
  glue e := by
    apply pullback.hom_ext
    · simp [D.glue]
    · simp

@[reassoc (attr := simp)]
theorem pinching_τ_fst (e : Fin D.numNodes) :
    (D.pinching T).τ e ≫ pullback.fst _ _ = T.hom ≫ D.pinchingOverField.τ e := by
  simp [Pinching.τ, pinching, pinchingOverField]

@[reassoc (attr := simp)]
theorem pinching_τ_snd (e : Fin D.numNodes) :
    (D.pinching T).τ e ≫ pullback.snd _ _ = 𝟙 T.left := by
  simp [Pinching.τ, pinching]

/-- Projection from the pinching datum over `T` to the datum over the field. -/
def pinchingToField : Pinching.Map (D.pinching T) D.pinchingOverField where
  f := pullback.fst p T.hom
  c i := pullback.fst (D.c i) T.hom
  t := T.hom
  comp_π i := (D.baseChange_fst T i).symm
  comp_σ b e := D.branchSection_fst T b e

/-- The map of pinching data induced by a morphism of bases over the field. -/
def pinchingMap {T T' : Over (Spec (.of k))} (g : T' ⟶ T) :
    Pinching.Map (D.pinching T') (D.pinching T) where
  f := baseChangeMap p g
  c i := baseChangeMap (D.c i) g
  t := g.left
  comp_π i := by
    change baseChangeMap (D.c i) g ≫ D.baseChange i T = D.baseChange i T' ≫ baseChangeMap p g
    apply pullback.hom_ext <;> simp
  comp_σ b e := by
    change D.branchSection T' b e ≫ baseChangeMap (D.c (D.branch b e)) g = g.left ≫ D.branchSection T b e
    apply pullback.hom_ext <;> simp

end Langlands.AbelianScheme.NodalNormalization
