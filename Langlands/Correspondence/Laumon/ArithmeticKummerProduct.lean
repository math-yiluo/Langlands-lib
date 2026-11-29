import Langlands.Correspondence.Laumon.ArithmeticKummerEvaluation
import Langlands.Correspondence.Laumon.CondensedCharacterCoverAdjoint
import Langlands.Correspondence.Laumon.KummerRootMaps

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory ProEtale ArtinSchreierTrace
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Geometry

variable {Y : Scheme.{u}} {n : ℕ} {f g ζ : Γ(Y, ⊤)} (hζ : ζ ^ n = 1)

/-- The fibre product of the root covers of `f` and `g` over their common base. -/
abbrev kummerProductCover (Y : Scheme.{u}) (n : ℕ) (f g : Γ(Y, ⊤)) : Scheme.{u} :=
  pullback (Y.kummerCoverπ n f) (Y.kummerCoverπ n g)

/-- The structure map of the product root cover. -/
abbrev kummerProductπ (Y : Scheme.{u}) (n : ℕ) (f g : Γ(Y, ⊤)) :
    kummerProductCover Y n f g ⟶ Y :=
  pullback.fst _ _ ≫ Y.kummerCoverπ n f

private abbrev firstRoot (Y : Scheme.{u}) (n : ℕ) (f g : Γ(Y, ⊤)) :
    kummerProductCover Y n f g ⟶ Y.kummerCover n f :=
  pullback.fst _ _

private abbrev secondRoot (Y : Scheme.{u}) (n : ℕ) (f g : Γ(Y, ⊤)) :
    kummerProductCover Y n f g ⟶ Y.kummerCover n g :=
  pullback.snd _ _

private def productDeckMap (a : ZMod n × ZMod n) :
    kummerProductCover Y n f g ⟶ kummerProductCover Y n f g :=
  pullback.lift (firstRoot Y n f g ≫ Scheme.kummerVadd ζ hζ a.1.val)
    (secondRoot Y n f g ≫ Scheme.kummerVadd ζ hζ a.2.val) (by
    simp only [Category.assoc, Scheme.kummerVadd_comp_π]
    exact pullback.condition)

@[reassoc (attr := simp)]
private theorem productDeckMap_fst (a : ZMod n × ZMod n) :
    productDeckMap hζ a ≫ firstRoot Y n f g =
      firstRoot Y n f g ≫ Scheme.kummerVadd ζ hζ a.1.val :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem productDeckMap_snd (a : ZMod n × ZMod n) :
    productDeckMap hζ a ≫ secondRoot Y n f g =
      secondRoot Y n f g ≫ Scheme.kummerVadd ζ hζ a.2.val :=
  pullback.lift_snd _ _ _

/-- Independent root translations act on the two factors of the product cover. -/
def kummerProductTranslation (a : ZMod n × ZMod n) :
    Over.mk (kummerProductπ Y n f g) ⟶ Over.mk (kummerProductπ Y n f g) :=
  Over.homMk (productDeckMap hζ a) (by
    change productDeckMap hζ a ≫ firstRoot Y n f g ≫ Y.kummerCoverπ n f =
      firstRoot Y n f g ≫ Y.kummerCoverπ n f
    rw [productDeckMap_fst_assoc, Scheme.kummerVadd_comp_π])

private theorem productTranslation_zero :
    kummerProductTranslation (f := f) (g := g) hζ 0 = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change productDeckMap hζ (0 : ZMod n × ZMod n) = 𝟙 _
  apply pullback.hom_ext
  · simp only [productDeckMap_fst, Prod.fst_zero, ZMod.val_zero,
      Scheme.kummerVadd_zero, Category.comp_id, Category.id_comp]
  · simp only [productDeckMap_snd, Prod.snd_zero, ZMod.val_zero,
      Scheme.kummerVadd_zero, Category.comp_id, Category.id_comp]

variable [NeZero n]

private theorem productTranslation_add (a b : ZMod n × ZMod n) :
    kummerProductTranslation (f := f) (g := g) hζ (a + b) =
      kummerProductTranslation hζ a ≫ kummerProductTranslation hζ b := by
  apply Over.OverMorphism.ext
  change productDeckMap hζ (a + b) = productDeckMap hζ a ≫ productDeckMap hζ b
  apply pullback.hom_ext
  · simp only [Category.assoc, productDeckMap_fst_assoc, productDeckMap_fst,
      Prod.fst_add, ZMod.val_add, Scheme.kummerVadd_mod, Scheme.kummerVadd_add]
  · simp only [Category.assoc, productDeckMap_snd_assoc, productDeckMap_snd,
      Prod.snd_add, ZMod.val_add, Scheme.kummerVadd_mod, Scheme.kummerVadd_add]

/-- The product of the two cyclic Kummer actions, with indices raised to the scheme universe. -/
def kummerProductAction : Multiplicative (ULift.{u} (ZMod n × ZMod n)) →*
    Aut (Over.mk (kummerProductπ Y n f g)) where
  toFun a := Aut.of
    { hom := kummerProductTranslation hζ a.toAdd.down
      inv := kummerProductTranslation hζ (-a.toAdd.down)
      hom_inv_id := by rw [← productTranslation_add, add_neg_cancel, productTranslation_zero]
      inv_hom_id := by rw [← productTranslation_add, neg_add_cancel, productTranslation_zero] }
  map_one' := by
    apply Aut.isoEquiv.injective
    apply Iso.ext
    exact productTranslation_zero hζ
  map_mul' a b := by
    apply Aut.isoEquiv.injective
    apply Iso.ext
    change kummerProductTranslation hζ (a.toAdd.down + b.toAdd.down) =
      kummerProductTranslation hζ b.toAdd.down ≫ kummerProductTranslation hζ a.toAdd.down
    rw [add_comm, productTranslation_add]

theorem isFinite_kummerProductπ (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f) (hg : IsUnit g) :
    IsFinite (kummerProductπ Y n f g) := by
  let : IsFinite (Y.kummerCoverπ n f) := (Scheme.kummerFiniteEtale hn hf).property
  let : IsFinite (Y.kummerCoverπ n g) := (Scheme.kummerFiniteEtale hn hg).property
  infer_instance

theorem etale_kummerProductπ (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f) (hg : IsUnit g) :
    Etale (kummerProductπ Y n f g) := by
  let : Etale (Y.kummerCoverπ n f) := (Scheme.kummerFiniteEtale hn hf).obj.prop
  let : Etale (Y.kummerCoverπ n g) := (Scheme.kummerFiniteEtale hn hg).obj.prop
  infer_instance

section Torsor

variable [ConnectedSpace Y] (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f) (hg : IsUnit g)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (hprim : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)

include hζ hn hf hg s hprim in
theorem surjective_kummerProductπ : Surjective (kummerProductπ Y n f g) := by
  let : Surjective (Y.kummerCoverπ n f) :=
    (Scheme.EtaleTorsor.kummer ζ hζ hn hf s hprim).surjective
  let : Surjective (Y.kummerCoverπ n g) :=
    (Scheme.EtaleTorsor.kummer ζ hζ hn hg s hprim).surjective
  infer_instance

include hn hf hg s hprim in
/-- The two independent translations act transitively on each geometric fibre. -/
theorem kummerProduct_exists_translation {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (a b : Spec (.of Ω') ⟶ kummerProductCover Y n f g)
    (h : a ≫ kummerProductπ Y n f g = b ≫ kummerProductπ Y n f g) :
    ∃ i : ULift.{u} (ZMod n × ZMod n),
      a = b ≫ (kummerProductAction (f := f) (g := g) hζ (Multiplicative.ofAdd i)).asIso.hom.left := by
  have hf' : (a ≫ firstRoot Y n f g) ≫ Y.kummerCoverπ n f =
      (b ≫ firstRoot Y n f g) ≫ Y.kummerCoverπ n f := by
    simpa only [Category.assoc, kummerProductπ] using h
  have hg' : (a ≫ secondRoot Y n f g) ≫ Y.kummerCoverπ n g =
      (b ≫ secondRoot Y n f g) ≫ Y.kummerCoverπ n g := by
    simp only [Category.assoc]
    have hw : secondRoot Y n f g ≫ Y.kummerCoverπ n g = kummerProductπ Y n f g :=
      pullback.condition.symm
    rw [hw]
    exact h
  obtain ⟨i, hi⟩ := kummerCover_exists_translation hζ hn hf s hprim _ _ hf'
  obtain ⟨j, hj⟩ := kummerCover_exists_translation hζ hn hg s hprim _ _ hg'
  refine ⟨⟨(i, j)⟩, ?_⟩
  change a = b ≫ productDeckMap hζ (i, j)
  apply pullback.hom_ext
  · simpa only [Category.assoc, productDeckMap_fst, kummerCoverAction_hom,
      kummerCoverTranslation, Over.homMk_left] using! hi
  · simpa only [Category.assoc, productDeckMap_snd, kummerCoverAction_hom,
      kummerCoverTranslation, Over.homMk_left] using! hj

end Torsor

omit [NeZero n] in
private theorem comp_kummerCoverMul {A B : Scheme.{u}} (t : A ⟶ B)
    (a : B ⟶ Y.kummerCover n f) (b : B ⟶ Y.kummerCover n g)
    (w : a ≫ Y.kummerCoverπ n f = b ≫ Y.kummerCoverπ n g) :
    t ≫ Scheme.kummerCoverMul a b w =
      Scheme.kummerCoverMul (t ≫ a) (t ≫ b) (by simp only [Category.assoc, w]) := by
  apply Scheme.kummerCover_hom_ext
  · simp only [Category.assoc, Scheme.kummerCoverMul_comp_π]
  · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      Scheme.kummerCoverMul_appTop_root, map_mul]

section Quotient

variable (g₀ : Γ(Y, ⊤)ˣ)

/-- The map of root covers given by the quotient of the two tautological roots. -/
def kummerProductQuotient : kummerProductCover Y n f (g₀ : Γ(Y, ⊤)) ⟶
    Y.kummerCover n (f * (↑g₀⁻¹ : Γ(Y, ⊤))) :=
  Scheme.kummerCoverMul (firstRoot Y n f (g₀ : Γ(Y, ⊤)))
    (secondRoot Y n f (g₀ : Γ(Y, ⊤)) ≫ Scheme.kummerCoverInv Y n g₀) (by
      rw [Category.assoc, Scheme.kummerCoverInv_comp_π]
      exact pullback.condition)

/-- The quotient of two roots transforms by the difference of the deck indices. -/
theorem kummerProductQuotient_vadd (a : ZMod n × ZMod n) :
    productDeckMap (f := f) (g := (g₀ : Γ(Y, ⊤))) hζ a ≫ kummerProductQuotient g₀ =
      kummerProductQuotient g₀ ≫
        Scheme.kummerVadd ζ hζ (f := f * (↑g₀⁻¹ : Γ(Y, ⊤))) (a.1 - a.2).val := by
  let p := firstRoot Y n f (g₀ : Γ(Y, ⊤))
  let q := secondRoot Y n f (g₀ : Γ(Y, ⊤))
  let v := Scheme.kummerCoverInv Y n g₀
  have w : p ≫ Y.kummerCoverπ n f = (q ≫ v) ≫ Y.kummerCoverπ n (↑g₀⁻¹ : Γ(Y, ⊤)) := by
    rw [Category.assoc, Scheme.kummerCoverInv_comp_π]
    exact pullback.condition
  have hm := Scheme.kummerCoverMul_vadd p (q ≫ v) w ζ hζ a.1.val (-a.2).val
  simp only [p, q, v, Category.assoc] at hm
  simp only [kummerProductQuotient, comp_kummerCoverMul, productDeckMap_fst,
    productDeckMap_snd_assoc, Scheme.kummerCoverInv_vadd, hm]
  rw [sub_eq_add_neg, ZMod.val_add, Scheme.kummerVadd_mod]

end Quotient

private abbrev productOver (Y : Scheme.{u}) (n : ℕ) (f g : Γ(Y, ⊤)) :=
  Over.mk (kummerProductπ Y n f g)

private def productFst : productOver Y n f g ⟶ kummerCoverOver Y n f :=
  Over.homMk (firstRoot Y n f g) rfl

private def productSnd : productOver Y n f g ⟶ kummerCoverOver Y n g :=
  Over.homMk (secondRoot Y n f g) (pullback.condition.symm)

private def quotientOver (g₀ : Γ(Y, ⊤)ˣ) :
    productOver Y n f (g₀ : Γ(Y, ⊤)) ⟶ kummerCoverOver Y n (f * (↑g₀⁻¹ : Γ(Y, ⊤))) :=
  Over.homMk (kummerProductQuotient g₀) (Scheme.kummerCoverMul_comp_π _ _ _)

private theorem productFst_equivariant (a : ULift.{u} (ZMod n × ZMod n)) :
    (kummerProductAction (f := f) (g := g) hζ (Multiplicative.ofAdd a)).asIso.hom ≫ productFst =
      productFst ≫ kummerCoverTranslation hζ a.down.1 :=
  Over.OverMorphism.ext (productDeckMap_fst hζ a.down)

private theorem productSnd_equivariant (a : ULift.{u} (ZMod n × ZMod n)) :
    (kummerProductAction (f := f) (g := g) hζ (Multiplicative.ofAdd a)).asIso.hom ≫ productSnd =
      productSnd ≫ kummerCoverTranslation hζ a.down.2 :=
  Over.OverMorphism.ext (productDeckMap_snd hζ a.down)

private theorem quotientOver_equivariant (g₀ : Γ(Y, ⊤)ˣ) (a : ULift.{u} (ZMod n × ZMod n)) :
    (kummerProductAction (f := f) (g := (g₀ : Γ(Y, ⊤))) hζ
        (Multiplicative.ofAdd a)).asIso.hom ≫ quotientOver g₀ =
      quotientOver g₀ ≫ kummerCoverTranslation hζ (a.down.1 - a.down.2) :=
  Over.OverMorphism.ext (kummerProductQuotient_vadd hζ g₀ a.down)

end Geometry

private def firstIndex (n : ℕ) : ULift.{u} (ZMod n × ZMod n) →+ ZMod n where
  toFun a := a.down.1
  map_zero' := rfl
  map_add' _ _ := rfl

private def secondIndex (n : ℕ) : ULift.{u} (ZMod n × ZMod n) →+ ZMod n where
  toFun a := a.down.2
  map_zero' := rfl
  map_add' _ _ := rfl

private def quotientIndex (n : ℕ) : ULift.{u} (ZMod n × ZMod n) →+ ZMod n :=
  firstIndex n - secondIndex n

section Coefficients

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

attribute [local irreducible] CondensedRing.upperStar CondensedRing.lowerStar
  CondensedRing.upperStarLowerStarAdjunction

variable {Y : Scheme.{u}} {n : ℕ} {f ζ : Γ(Y, ⊤)} (hζ : ζ ^ n = 1)
    (ℓ : ℕ) [Fact ℓ.Prime]

private theorem quotientCharacter_eq (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    (condensedKummerCharacter.{u} ℓ χ).compAddMonoidHom (quotientIndex n) =
      (condensedKummerCharacter.{u} ℓ χ).compAddMonoidHom (firstIndex n) *
        (condensedKummerCharacter.{u} ℓ χ⁻¹).compAddMonoidHom (secondIndex n) := by
  apply DFunLike.ext
  intro a
  change condensedKummerCharacter.{u} ℓ χ (a.down.1 - a.down.2) =
    condensedKummerCharacter.{u} ℓ χ a.down.1 * condensedKummerCharacter.{u} ℓ χ⁻¹ a.down.2
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  rfl

variable [NeZero n]

private theorem isUnit_productCharacterOrder :
    IsUnit (Fintype.card (ULift.{u} (ZMod n × ZMod n)) :
      MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
  rw [Fintype.card_ulift, Fintype.card_prod, Nat.cast_mul]
  exact (isUnit_kummerCharacterOrder (n := n) ℓ).mul
    (isUnit_kummerCharacterOrder (n := n) ℓ)

private abbrev kummerImageInclusion (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :=
  image.ι (condensedKummerProjector (f := f) hζ ℓ χ).asHom

private theorem kummerCoverMap_eigenmap {P : Over Y}
    (σ : Multiplicative (ULift.{u} (ZMod n × ZMod n)) →* Aut P)
    (p : P ⟶ kummerCoverOver Y n f)
    (e : ULift.{u} (ZMod n × ZMod n) →+ ZMod n)
    (w : ∀ a, (σ (Multiplicative.ofAdd a)).asIso.hom ≫ p =
      p ≫ kummerCoverTranslation hζ (e a))
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ha : IsIso ((CondensedRing.upperStar 𝐐[ℓ] P.hom).map
      (kummerImageInclusion hζ ℓ χ ≫ condensedPull 𝐐[ℓ] p) ≫
      (CondensedRing.upperStarLowerStarAdjunction 𝐐[ℓ] P.hom).counit.app
        (condensedUnit 𝐐[ℓ] P.left))) :
    CondensedEigenmap 𝐐[ℓ] P (ULift.{u} (ZMod n × ZMod n)) σ
      ((condensedKummerCharacter ℓ χ).compAddMonoidHom e)
      (kummerImageInclusion hζ ℓ χ ≫ condensedPull 𝐐[ℓ] p) := by
  refine condensedEigenmap_comp_cover 𝐐[ℓ] p _ σ _
    (fun a ↦ kummerCoverTranslation hζ (e a)) w _ (fun a ↦ ?_) ha
  exact condensedProjector_image_eigen 𝐐[ℓ] (kummerCoverOver Y n f) (ZMod n)
    (kummerCoverTranslation hζ) (kummerCoverTranslation_add hζ)
    (condensedKummerCharacter ℓ χ) (e a)

variable [ConnectedSpace Y] (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (hprim : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)

include hn hf s hprim in
private theorem kummerCoverMap_adjoint_isIso {T : Scheme.{u}} (π : T ⟶ Y)
    (p : Over.mk π ⟶ kummerCoverOver Y n f) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    IsIso ((CondensedRing.upperStar 𝐐[ℓ] (Over.mk π).hom).map
      (kummerImageInclusion hζ ℓ χ ≫ condensedPull 𝐐[ℓ] p) ≫
      (CondensedRing.upperStarLowerStarAdjunction 𝐐[ℓ] (Over.mk π).hom).counit.app
        (condensedUnit 𝐐[ℓ] (Over.mk π).left)) := by
  let Q := kummerCoverOver Y n f
  let : Etale Q.hom := (Scheme.kummerFiniteEtale hn hf).obj.prop
  exact isIso_character_coverMapAdjoint 𝐐[ℓ] p (ZMod n)
    (kummerCoverAction hζ) (condensedKummerCharacter ℓ χ)
    (isUnit_kummerCharacterOrder (n := n) ℓ) (kummerCover_split hζ hn hf s hprim)

include hn hf s hprim in
private theorem kummerCoverMap_split_eigenmap {T : Scheme.{u}} (π : T ⟶ Y)
    (σ : Multiplicative (ULift.{u} (ZMod n × ZMod n)) →* Aut (Over.mk π))
    (p : Over.mk π ⟶ kummerCoverOver Y n f)
    (e : ULift.{u} (ZMod n × ZMod n) →+ ZMod n)
    (w : ∀ a, (σ (Multiplicative.ofAdd a)).asIso.hom ≫ p =
      p ≫ kummerCoverTranslation hζ (e a))
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    CondensedEigenmap 𝐐[ℓ] (Over.mk π) (ULift.{u} (ZMod n × ZMod n)) σ
      ((condensedKummerCharacter ℓ χ).compAddMonoidHom e)
      (kummerImageInclusion hζ ℓ χ ≫ condensedPull 𝐐[ℓ] p) :=
  kummerCoverMap_eigenmap hζ ℓ σ p e w χ
    (kummerCoverMap_adjoint_isIso hζ ℓ hn hf s hprim π p χ)

include hn hf s hprim in
private theorem nonempty_iso_tensor_of_kummerProduct_eigenmaps {g : Γ(Y, ⊤)} (hg : IsUnit g)
    {χ₁ χ₂ χ : AddChar (ULift.{u} (ZMod n × ZMod n))
      (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    (w : χ = χ₁ * χ₂)
    {M₁ M₂ N : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj 𝐐[ℓ] Y)}
    {i₁ : M₁ ⟶ (CondensedRing.lowerStar 𝐐[ℓ] (productOver Y n f g).hom).obj
      (condensedUnit 𝐐[ℓ] (productOver Y n f g).left)}
    {i₂ : M₂ ⟶ (CondensedRing.lowerStar 𝐐[ℓ] (productOver Y n f g).hom).obj
      (condensedUnit 𝐐[ℓ] (productOver Y n f g).left)}
    {j : N ⟶ (CondensedRing.lowerStar 𝐐[ℓ] (productOver Y n f g).hom).obj
      (condensedUnit 𝐐[ℓ] (productOver Y n f g).left)}
    (h₁ : CondensedEigenmap 𝐐[ℓ] (productOver Y n f g) _ (kummerProductAction hζ) χ₁ i₁)
    (h₂ : CondensedEigenmap 𝐐[ℓ] (productOver Y n f g) _ (kummerProductAction hζ) χ₂ i₂)
    (hj : CondensedEigenmap 𝐐[ℓ] (productOver Y n f g) _ (kummerProductAction hζ) χ j) :
    Nonempty (M₁ ⊗ M₂ ≅ N) := by
  let P := productOver Y n f g
  let G := ULift.{u} (ZMod n × ZMod n)
  let σ := kummerProductAction (f := f) (g := g) hζ
  let : IsFinite P.hom := isFinite_kummerProductπ hn hf hg
  let : Etale P.hom := etale_kummerProductπ hn hf hg
  have hs : Function.Surjective P.hom.base := (surjective_kummerProductπ hζ hn hf hg s hprim).surj
  have htrans : ∀ (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω']
      (a b : Spec (.of Ω') ⟶ P.left), a ≫ P.hom = b ≫ P.hom →
        ∃ c : G, a = b ≫ (σ (Multiplicative.ofAdd c)).asIso.hom.left := by
    intro Ω' _ _ a b h
    exact kummerProduct_exists_translation hζ hn hf hg s hprim a b h
  exact nonempty_iso_tensor_of_condensedEigenmaps 𝐐[ℓ] P hs G σ χ₁ χ₂ χ w
    (isUnit_productCharacterOrder (n := n) ℓ) htrans i₁ i₂ j h₁ h₂ hj

include hn hf s hprim in
/-- The Kummer line of `f / g₀` is the tensor of the first character line
with the inverse character line of `g₀`. -/
theorem nonempty_iso_condensedKummerLine_quotient
    (g₀ : Γ(Y, ⊤)ˣ) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty (condensedKummerLine (f := f) hζ ℓ χ ⊗
      condensedKummerLine (f := (g₀ : Γ(Y, ⊤))) hζ ℓ χ⁻¹ ≅
      condensedKummerLine (f := f * (↑g₀⁻¹ : Γ(Y, ⊤))) hζ ℓ χ) := by
  let g : Γ(Y, ⊤) := g₀
  let π := kummerProductπ Y n f g
  let σ := kummerProductAction (f := f) (g := g) hζ
  let p₁ := productFst (Y := Y) (n := n) (f := f) (g := g)
  let p₂ := productSnd (Y := Y) (n := n) (f := f) (g := g)
  let q := quotientOver (f := f) (n := n) g₀
  have h₁ := kummerCoverMap_split_eigenmap hζ ℓ hn hf s hprim π σ p₁
    (firstIndex n) (productFst_equivariant hζ) χ
  have h₂ := kummerCoverMap_split_eigenmap hζ ℓ hn g₀.isUnit s hprim π σ p₂
    (secondIndex n) (productSnd_equivariant hζ) χ⁻¹
  have hq := kummerCoverMap_split_eigenmap hζ ℓ hn (hf.mul g₀⁻¹.isUnit) s hprim π σ q
    (quotientIndex n) (quotientOver_equivariant hζ g₀) χ
  exact nonempty_iso_tensor_of_kummerProduct_eigenmaps hζ ℓ hn hf s hprim g₀.isUnit
    (quotientCharacter_eq ℓ χ) h₁ h₂ hq

end Coefficients

end Langlands.Henniart.Laumon
