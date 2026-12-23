import Langlands.Ngo.Support.SameCharacterSupport
import WeilConjectures.SixFunctors.ProEtale.Adic.PadicIntIsogenyLisse
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseLocallyFree

/-! # The stable top sheaf of a component quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

section Orbit
variable {C : Type w} [Category.{z} C] {L T B : C} {Γ : Type v} [Group Γ]

/-- A quotient of the regular orbit of `L` with its augmentation. The translates
of `e` jointly generate `T`, and trace sends each translate to the identity. -/
def HasOrbitTrace (τ : Γ →* End T) (e : L ⟶ T) (tr : T ⟶ L) : Prop :=
  (∀ g, (e ≫ (τ g).asHom) ≫ tr = 𝟙 L) ∧
  ∀ (Y : C) (a b : T ⟶ Y), (∀ g, (e ≫ (τ g).asHom) ≫ a = (e ≫ (τ g).asHom) ≫ b) → a = b

/-- A presentation by the regular permutation object and the usual augmentation
suffices. Equivariance is only needed on the translates of the identity. -/
theorem HasOrbitTrace.of_quotient {τ : Γ →* End T} {tr : T ⟶ L}
    [HasCoproduct (fun _ : Γ => L)] (q : (∐ fun _ : Γ => L) ⟶ T) [Epi q]
    (equiv : ∀ g, (Sigma.ι (fun _ : Γ => L) 1 ≫ q) ≫ (τ g).asHom =
      Sigma.ι (fun _ : Γ => L) g ≫ q)
    (aug : q ≫ tr = Sigma.desc (fun _ : Γ => 𝟙 L)) :
    HasOrbitTrace τ (Sigma.ι (fun _ : Γ => L) 1 ≫ q) tr := by
  constructor
  · intro g
    rw [equiv, Category.assoc, aug, Sigma.ι_comp_desc]
  · intro Y a b h
    apply (cancel_epi q).mp
    refine Sigma.hom_ext _ _ fun g => ?_
    rw [← Category.assoc, ← Category.assoc, ← equiv]
    exact h g

variable [Preadditive C] [Fintype Γ] {τ : Γ →* End T} {e : L ⟶ T} {tr : T ⟶ L}

/-- The unnormalized norm factors through trace, even for a quotient with
varying stabilizers. -/
theorem HasOrbitTrace.norm (h : HasOrbitTrace τ e tr) :
    ∑ g, (τ g).asHom = tr ≫ (∑ g, e ≫ (τ g).asHom) := by
  apply h.2
  intro g
  rw [← Category.assoc _ tr, h.1, Category.id_comp, Preadditive.comp_sum]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun t => by
    change (e ≫ (τ g).asHom) ≫ (τ t).asHom = e ≫ (τ (t * g)).asHom
    rw [Category.assoc, map_mul]; rfl

/-- On the universal invariant subobject, trace and the orbit sum compose
in both orders to multiplication by the group order. -/
theorem HasOrbitTrace.isIso_trace [Balanced C] (h : HasOrbitTrace τ e tr)
    (i : B ⟶ T) [Mono i] (fix : ∀ g, i ≫ (τ g).asHom = i)
    (univ : ∀ (Y : C) (a : Y ⟶ T), (∀ g, a ≫ (τ g).asHom = a) → ∃ b : Y ⟶ B, b ≫ i = a)
    (hL : IsIso (Fintype.card Γ • 𝟙 L)) (hB : IsIso (Fintype.card Γ • 𝟙 B)) :
    IsIso (i ≫ tr) := by
  obtain ⟨q, hq⟩ := univ L (∑ g, e ≫ (τ g).asHom) (by
    intro g
    rw [Preadditive.sum_comp]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun t => by
      change (e ≫ (τ t).asHom) ≫ (τ g).asHom = e ≫ (τ (g * t)).asHom
      rw [Category.assoc, map_mul]; rfl)
  have right : q ≫ (i ≫ tr) = Fintype.card Γ • 𝟙 L := by
    rw [← Category.assoc, hq, Preadditive.sum_comp]
    simp only [h.1, Finset.sum_const, Finset.card_univ]
  have left : (i ≫ tr) ≫ q = Fintype.card Γ • 𝟙 B := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hq, Category.assoc, ← h.norm, Preadditive.comp_sum,
      Preadditive.nsmul_comp, Category.id_comp]
    simp only [fix, Finset.sum_const, Finset.card_univ]
  have : Epi (i ≫ tr) := epi_of_epi_fac right
  have : Mono (i ≫ tr) := mono_of_mono_fac left
  exact isIso_of_mono_of_epi _

end Orbit

attribute [local instance 30000] adicDerived
variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K]
  [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
  {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  {Γ : Type v} [CommGroup Γ] [Fintype Γ]

theorem isIso_nsmul_module_id {X : Scheme.{u}} (T : Modules ℓ X) (n : ℕ) (hn : n ≠ 0) :
    IsIso (n • 𝟙 T) := by
  let E := adicSheafEquivCondensedMod ℓ X
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  rw [← isIso_iff_of_reflects_iso _ E.inverse, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, ← natCast_zsmul]
  exact isIso_zsmul_id_adicSheaf ℓ _ (by exact_mod_cast hn)

theorem supportScalar_one (A : Db ℓ S.left) : supportScalar ℓ S A 1 = 𝟙 A := by
  have h : fiberScalar ℓ S 1 = 𝟙 _ := by
    unfold fiberScalar
    dsimp only
    rw [map_one, End.one_asHom, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  rw [supportScalar, h, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- The trivial-character piece in ordinary cohomology of a component
quotient is constant. This applies to degree `2d` on the geometric base. -/
theorem stableTopConstant {A : Db ℓ S.left} {n : ℤ}
    {τ : Γ →* End ((ordinary ℓ S.left n).obj A)} {B : Modules ℓ S.left}
    {e : Mod.regular (coeff ℓ S.left) ⟶ (ordinary ℓ S.left n).obj A}
    {tr : (ordinary ℓ S.left n).obj A ⟶ Mod.regular (coeff ℓ S.left)}
    (h : HasOrbitTrace τ e tr) (piece : IsCharacterPiece ℓ S 1 (ordinary ℓ S.left n) A τ B) :
    Nonempty (B ≅ Mod.regular (coeff ℓ S.left)) ∧ IsLocallyFree (coeff ℓ S.left) B := by
  obtain ⟨r, fix, univ⟩ := piece
  simp only [MonoidHom.one_apply, Units.val_one, supportScalar_one, CategoryTheory.Functor.map_id,
    Category.comp_id] at fix univ
  have := h.isIso_trace r.i fix univ (isIso_nsmul_module_id _ _ Fintype.card_ne_zero)
    (isIso_nsmul_module_id _ _ Fintype.card_ne_zero)
  let α := asIso (r.i ≫ tr)
  refine ⟨⟨α⟩, ?_⟩
  exact IsLocallyFree.of_iso (adicSheafEquivCondensedModUnitIso ℓ S.left ≪≫ α.symm)
    (isAdicLisseSheaf_adicConstantSheaf S.left).isLocallyFree

end Langlands.Ngo.Nonstandard
