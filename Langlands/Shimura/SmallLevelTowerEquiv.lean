import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelGaloisTower
import Langlands.Shimura.RestrictedLevelScalarExtension
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Identifying a tower over sufficiently small levels with a given representation

Let `F` be a level-trivial presheaf of modules on the sufficiently small levels of an algebra
with involution `σ`, assume that such levels exist, and let `τ` be a representation of the
finite-adelic points `G(A_f)` on `M`. Linear maps `ℓ U : F(U) → M` that are injective, whose
images span `M`, and that transform under every transporter `b : V ⟶ U` by `τ` of its ordinary
element `(unop b.element)⁻¹` induce an isomorphism of representations from the colimit
`towerAction F hF` onto `τ` (`towerEquivOfLegs`). For an isomorphism `ℂ ⊗_k H ≅ H'` of
presheaves and such maps out of `H'` into a direct sum `⨁_χ N_χ` whose images contain every
summand vector, the tower of `U ↦ ℂ ⊗_k (I → H(U))`, for finite `I` such that this presheaf is
level-trivial, is `⨁_{(j, χ) ∈ I × X} N_χ` (`nonempty_complexPiPresheaf_towerEquiv`). See
`SmallLevelTowerEquiv.md`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct DirectSum

namespace Langlands.Shimura

/-! ### Finite powers of direct sums -/

section PiDirectSum

variable {R : Type*} [CommSemiring R] (I : Type*) [Fintype I] [DecidableEq I] {X : Type*}
  [DecidableEq X] (N : X → Type*) [∀ χ, AddCommMonoid (N χ)] [∀ χ, Module R (N χ)]

/-- The map `(I → ⨁ χ, N χ) → ⨁ (j, χ) : I × X, N χ` placing the `j`-th coordinate in the
summands indexed by `j`. -/
def piDirectSumToProd : (I → ⨁ χ, N χ) →ₗ[R] ⨁ p : I × X, N p.2 :=
  ∑ j : I, DirectSum.toModule R X (⨁ p : I × X, N p.2)
    (fun χ => DirectSum.lof R (I × X) (fun p => N p.2) (j, χ)) ∘ₗ LinearMap.proj j

/-- The inverse map `⨁ (j, χ) : I × X, N χ → (I → ⨁ χ, N χ)`. -/
def prodDirectSumToPi : (⨁ p : I × X, N p.2) →ₗ[R] I → ⨁ χ, N χ :=
  DirectSum.toModule R (I × X) (I → ⨁ χ, N χ)
    fun p => LinearMap.single R (fun _ : I => ⨁ χ, N χ) p.1 ∘ₗ DirectSum.lof R X N p.2

omit [Fintype I] in
theorem prodDirectSumToPi_toModule (j : I) (y : ⨁ χ, N χ) :
    prodDirectSumToPi (R := R) I N (DirectSum.toModule R X (⨁ p : I × X, N p.2)
      (fun χ => DirectSum.lof R (I × X) (fun p => N p.2) (j, χ)) y) = Pi.single j y := by
  have h : prodDirectSumToPi (R := R) I N ∘ₗ DirectSum.toModule R X (⨁ p : I × X, N p.2)
      (fun χ => DirectSum.lof R (I × X) (fun p => N p.2) (j, χ)) =
      LinearMap.single R (fun _ : I => ⨁ χ, N χ) j := by
    apply DirectSum.linearMap_ext
    intro χ
    apply LinearMap.ext
    intro n
    simp [prodDirectSumToPi, DirectSum.toModule_lof]
  exact LinearMap.congr_fun h y

theorem prodDirectSumToPi_piDirectSumToProd (f : I → ⨁ χ, N χ) :
    prodDirectSumToPi (R := R) I N (piDirectSumToProd (R := R) I N f) = f := by
  rw [piDirectSumToProd, LinearMap.sum_apply, map_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (Finset.univ_sum_single f)
  exact prodDirectSumToPi_toModule I N j (f j)

theorem piDirectSumToProd_injective : Function.Injective (piDirectSumToProd (R := R) I N) :=
  Function.LeftInverse.injective (prodDirectSumToPi_piDirectSumToProd I N)

theorem piDirectSumToProd_single_lof (j : I) (χ : X) (n : N χ) :
    piDirectSumToProd (R := R) I N (Pi.single j (DirectSum.lof R X N χ n)) =
      DirectSum.lof R (I × X) (fun p => N p.2) (j, χ) n := by
  rw [piDirectSumToProd, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp [DirectSum.toModule_lof]
  · intro j' _ hj'
    simp [hj']
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- `piDirectSumToProd` intertwines a family of endomorphisms of the summands applied in each
coordinate with the same family on the summands indexed by `I × X`. -/
theorem piDirectSumToProd_lmap (f : ∀ χ, N χ →ₗ[R] N χ) (y : I → ⨁ χ, N χ) :
    piDirectSumToProd (R := R) I N (fun j => DirectSum.lmap f (y j)) =
      DirectSum.lmap (fun p : I × X => f p.2) (piDirectSumToProd (R := R) I N y) := by
  have h : ∀ j : I, DirectSum.toModule R X (⨁ p : I × X, N p.2)
      (fun χ => DirectSum.lof R (I × X) (fun p => N p.2) (j, χ)) ∘ₗ DirectSum.lmap f =
      DirectSum.lmap (fun p : I × X => f p.2) ∘ₗ DirectSum.toModule R X (⨁ p : I × X, N p.2)
        (fun χ => DirectSum.lof R (I × X) (fun p => N p.2) (j, χ)) := by
    intro j
    apply DirectSum.linearMap_ext
    intro χ
    apply LinearMap.ext
    intro n
    simp [DirectSum.toModule_lof, DirectSum.lmap_lof]
  simp only [piDirectSumToProd, LinearMap.sum_apply, map_sum, LinearMap.comp_apply,
    LinearMap.proj_apply]
  exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (h j) (y j)

end PiDirectSum

/-! ### Scalar extension of a finite power -/

section PiRight

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (I : Type*) [Fintype I]
  [DecidableEq I] {M M' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']

/-- Under `A ⊗_k (I → M) ≅ (I → A ⊗_k M)`, the scalar extension of the coordinatewise map
`(I → M) → (I → M')` of `β` is the coordinatewise scalar extension of `β`. -/
theorem piRight_baseChange_pi (β : M →ₗ[k] M') (x : A ⊗[k] (I → M)) :
    TensorProduct.piRight k A A (fun _ : I => M')
        ((LinearMap.pi fun j => β ∘ₗ LinearMap.proj j).baseChange A x) =
      fun j => β.baseChange A (TensorProduct.piRight k A A (fun _ : I => M) x j) := by
  induction x using TensorProduct.inductionOn with
  | tmul a f =>
    funext j
    simp [LinearMap.baseChange_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    funext j
    simp only [Pi.add_apply, map_add]

end PiRight

/-- The pointwise power `X ↦ (I → H(X))` of a functor to modules. -/
def piPresheaf {C : Type*} [Category C] {k : Type} [CommRing k] (I : Type)
    (H : C ⥤ ModuleCat.{0} k) : C ⥤ ModuleCat.{0} k where
  obj U := ModuleCat.of k (I → H.obj U)
  map b := ModuleCat.ofHom <| LinearMap.pi fun j => (H.map b).hom.comp (LinearMap.proj j)
  map_id U := by
    simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    ext f j
    rfl
  map_comp a b := by
    simp only [Functor.map_comp, ModuleCat.hom_comp]
    ext f j
    rfl

end Langlands.Shimura

namespace Langlands.Shimura.SmallLevelGaloisTower

open CompactOpenLevel RestrictedLevelColimit

section Legs

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}
  {R : Type} [CommRing R] {Γ : Type} [Monoid Γ]
  (F : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} R) Γ) (hF : IsLevelTrivial F)
  {M : Type} [AddCommGroup M] [Module R M] (τ : Representation R σ.FiniteAdelicPoints M)
  (ℓ : ∀ U : σ.SmallLevelCategory, (F.obj (op U)).V →ₗ[R] M)
  (hnat : ∀ {U V : σ.SmallLevelCategory} (b : V ⟶ U) (x : (F.obj (op U)).V),
    ℓ V ((F.map b.op).hom.hom x) = τ (MulOpposite.unop b.hom.element)⁻¹ (ℓ U x))

local notation "small" => σ.LevelSufficientlySmall

/-- The cocone on the diagram of the tower whose legs are the maps `ℓ U`. Its compatibility
with inclusions of levels is the case of `hnat` with element `1`. -/
def legsCocone : Cocone (diagram (F ⋙ Action.forget (ModuleCat.{0} R) Γ)) where
  pt := ModuleCat.of R M
  ι :=
    { app := fun K => ModuleCat.ofHom (ℓ ⟨K.unop.val, K.unop.property⟩)
      naturality := fun K K' h => by
        ext x
        have e := hnat (restrictedHom small (K := ⟨K'.unop.val, K'.unop.property⟩)
          (L := ⟨K.unop.val, K.unop.property⟩) (leOfHom h.unop)) x
        rw [show (restrictedHom small (K := ⟨K'.unop.val, K'.unop.property⟩)
            (L := ⟨K.unop.val, K.unop.property⟩) (leOfHom h.unop)).hom.element = 1 from rfl,
          MulOpposite.unop_one, inv_one, map_one, Module.End.one_apply] at e
        exact e }

/-- The linear map from the tower to `M` induced by the maps `ℓ U`. -/
def towerDesc : (towerAction F hF).V →ₗ[R] M :=
  (colimit.desc (diagram (F ⋙ Action.forget (ModuleCat.{0} R) Γ)) (legsCocone F τ ℓ hnat)).hom

theorem towerDesc_ι_apply (U : σ.SmallLevelCategory) (x : (F.obj (op U)).V) :
    towerDesc F hF τ ℓ hnat ((ι (F ⋙ Action.forget (ModuleCat.{0} R) Γ) U).hom x) = ℓ U x :=
  congrArg (fun f => ModuleCat.Hom.hom f x)
    (colimit.ι_desc (legsCocone F τ ℓ hnat) (op ⟨U.obj, U.property⟩))

/-- If sufficiently small levels exist and every `ℓ U` is injective, so is the induced map on
the tower. -/
theorem towerDesc_injective [Nonempty σ.SmallLevelCategory]
    (hinj : ∀ U, Function.Injective (ℓ U)) : Function.Injective (towerDesc F hF τ ℓ hnat) := by
  refine (injective_iff_map_eq_zero (towerDesc F hF τ ℓ hnat)).mpr fun z hz => ?_
  obtain ⟨U, y, rfl⟩ := exists_ι_apply (F ⋙ Action.forget (ModuleCat.{0} R) Γ) z
  rw [towerDesc_ι_apply] at hz
  rw [hinj U (hz.trans (map_zero (ℓ U)).symm)]
  exact map_zero _

/-- If the images of the `ℓ U` cover `M`, the induced map on the tower is surjective. -/
theorem towerDesc_surjective (hspan : ∀ m : M, ∃ (U : σ.SmallLevelCategory) (x : (F.obj (op U)).V),
    ℓ U x = m) : Function.Surjective (towerDesc F hF τ ℓ hnat) := fun m => by
  obtain ⟨U, x, rfl⟩ := hspan m
  exact ⟨_, towerDesc_ι_apply F hF τ ℓ hnat U x⟩

/-- If sufficiently small levels exist, the induced map on the tower intertwines the action of
`G(A_f)` with `τ`: an element `g` acts on the tower through the transporter with opposite
element `op g⁻¹`, whose ordinary element is `g`. -/
theorem towerDesc_comp_representation [Nonempty σ.SmallLevelCategory]
    (g : σ.FiniteAdelicPoints) :
    towerDesc F hF τ ℓ hnat ∘ₗ (towerAction F hF).V.representation g =
      τ g ∘ₗ towerDesc F hF τ ℓ hnat := by
  apply LinearMap.ext
  intro z
  obtain ⟨U, x, rfl⟩ := exists_ι_apply (F ⋙ Action.forget (ModuleCat.{0} R) Γ) z
  change towerDesc F hF τ ℓ hnat ((towerAction F hF).V.obj.ρ g
      ((ι (F ⋙ Action.forget (ModuleCat.{0} R) Γ) U).hom x)) =
    τ g (towerDesc F hF τ ℓ hnat ((ι (F ⋙ Action.forget (ModuleCat.{0} R) Γ) U).hom x))
  rw [towerAction_representation_ι_apply, towerDesc_ι_apply, towerDesc_ι_apply]
  rw [hnat]
  change τ (MulOpposite.unop (MulOpposite.op g⁻¹))⁻¹ (ℓ U x) = _
  rw [MulOpposite.unop_op, inv_inv]

omit [Module.Finite ℚ B] in
include τ hnat in
/-- The image of `ℓ U` is contained in the image of `ℓ V` for a smaller level `V`: the
inclusion `V ⟶ U` has element `1`. -/
theorem range_le_range_of_le {U V : σ.SmallLevelCategory} (h : V.obj.subgroup ≤ U.obj.subgroup) :
    LinearMap.range (ℓ U) ≤ LinearMap.range (ℓ V) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(F.map (restrictedHom small h).op).hom.hom x, ?_⟩
  rw [hnat, show (restrictedHom small h).hom.element = 1 from rfl, MulOpposite.unop_one, inv_one,
    map_one, Module.End.one_apply]

include τ hnat in
/-- If sufficiently small levels exist and the images of the `ℓ U` span `M`, every vector of
`M` lies in the image of a single `ℓ U`, since these images are directed. -/
theorem exists_apply_eq_of_iSup_range_eq_top [Nonempty σ.SmallLevelCategory]
    (hspan : ⨆ U, LinearMap.range (ℓ U) = ⊤) (m : M) :
    ∃ (U : σ.SmallLevelCategory) (x : (F.obj (op U)).V), ℓ U x = m := by
  have hdir : Directed (· ≤ ·) fun U => LinearMap.range (ℓ U) := fun U₁ U₂ =>
    ⟨⟨inf U₁.obj U₂.obj, IsDownwardClosed.of_le (fun _ hx => hx.1) U₁.property⟩,
      range_le_range_of_le F τ ℓ hnat fun _ hx => hx.1,
      range_le_range_of_le F τ ℓ hnat fun _ hx => hx.2⟩
  have hm : m ∈ ⨆ U, LinearMap.range (ℓ U) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨U, x, hx⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hm
  exact ⟨U, x, hx⟩

/-- **The tower as a given representation.** If sufficiently small levels exist, injective maps
`ℓ U` from the levels of `F` to `M` whose images span `M` and that transform under every
transporter by `τ` of its ordinary element induce an isomorphism of representations of `G(A_f)`
from the tower of `F` onto `τ`. -/
def towerEquivOfLegs [Nonempty σ.SmallLevelCategory] (hinj : ∀ U, Function.Injective (ℓ U))
    (hspan : ⨆ U, LinearMap.range (ℓ U) = ⊤) :
    (towerAction F hF).V.representation.Equiv τ :=
  Representation.Equiv.mk
    (LinearEquiv.ofBijective (towerDesc F hF τ ℓ hnat)
      ⟨towerDesc_injective F hF τ ℓ hnat hinj, towerDesc_surjective F hF τ ℓ hnat
        (exists_apply_eq_of_iSup_range_eq_top F τ ℓ hnat hspan)⟩)
    (towerDesc_comp_representation F hF τ ℓ hnat)

@[simp] theorem towerEquivOfLegs_ι_apply [Nonempty σ.SmallLevelCategory]
    (hinj : ∀ U, Function.Injective (ℓ U)) (hspan : ⨆ U, LinearMap.range (ℓ U) = ⊤)
    (U : σ.SmallLevelCategory) (x : (F.obj (op U)).V) :
    towerEquivOfLegs F hF τ ℓ hnat hinj hspan
        ((ι (F ⋙ Action.forget (ModuleCat.{0} R) Γ) U).hom x) = ℓ U x :=
  towerDesc_ι_apply F hF τ ℓ hnat U x

end Legs

/-! ### Complexified finite powers of a presheaf -/

section Complexified

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}
  {k : Type} [Field k] [Algebra k ℂ]
  (Hb : σ.SmallLevelCategoryᵒᵖ ⥤ ModuleCat.{0} k)
  {Hc : σ.SmallLevelCategoryᵒᵖ ⥤ ModuleCat.{0} ℂ}
  (Θ : Hb ⋙ extensionUsingAlgebra (inferInstance : Algebra k ℂ) ≅ Hc)
  {X : Type} {N : X → Type} [∀ χ, AddCommGroup (N χ)] [∀ χ, Module ℂ (N χ)]
  (τ : ∀ χ, Representation ℂ σ.FiniteAdelicPoints (N χ))
  (μ : ∀ U : σ.SmallLevelCategory, Hc.obj (op U) →ₗ[ℂ] ⨁ χ, N χ)
  (hμ : ∀ {U V : σ.SmallLevelCategory} (b : V ⟶ U) (x : Hc.obj (op U)),
    μ V ((Hc.map b.op).hom x) =
      Representation.directSum τ (MulOpposite.unop b.hom.element)⁻¹ (μ U x))
  (I : Type)

/-- The presheaf `U ↦ ℂ ⊗_k (I → H(U))` with the trivial action of the trivial monoid. -/
abbrev complexPiPresheaf : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} ℂ) PUnit :=
  (piPresheaf I Hb ⋙ extensionUsingAlgebra (inferInstance : Algebra k ℂ)) ⋙
    trivialModuleAction ℂ

variable [Fintype I] [DecidableEq I] [DecidableEq X]

/-- The map `ℂ ⊗_k (I → H(U)) ≅ (I → ℂ ⊗_k H(U)) → (I → ⨁ χ, N χ) → ⨁ (j, χ), N χ` applying
`μ U ∘ Θ_U` in each coordinate. -/
def complexPiLeg (U : σ.SmallLevelCategory) :
    ((complexPiPresheaf Hb I).obj (op U)).V →ₗ[ℂ] ⨁ p : I × X, N p.2 :=
  piDirectSumToProd (R := ℂ) I N ∘ₗ LinearMap.compLeft (μ U ∘ₗ (Θ.hom.app (op U)).hom) I ∘ₗ
    (TensorProduct.piRight k ℂ ℂ fun _ : I => Hb.obj (op U)).toLinearMap

omit [Module.Finite ℚ B] in
theorem complexPiLeg_apply (U : σ.SmallLevelCategory)
    (x : ((complexPiPresheaf Hb I).obj (op U)).V) :
    complexPiLeg Hb Θ μ I U x = piDirectSumToProd (R := ℂ) I N fun j =>
      μ U ((Θ.hom.app (op U)).hom
        (TensorProduct.piRight k ℂ ℂ (fun _ : I => Hb.obj (op U)) x j)) :=
  rfl

omit [Module.Finite ℚ B] in
include hμ in
/-- The maps `complexPiLeg` transform under a transporter by the action of its ordinary
element on the summands. -/
theorem complexPiLeg_map {U V : σ.SmallLevelCategory} (b : V ⟶ U)
    (x : ((complexPiPresheaf Hb I).obj (op U)).V) :
    complexPiLeg Hb Θ μ I V (((complexPiPresheaf Hb I).map b.op).hom.hom x) =
      Representation.directSum (fun p : I × X => τ p.2) (MulOpposite.unop b.hom.element)⁻¹
        (complexPiLeg Hb Θ μ I U x) := by
  have hΘ : ∀ y, (Θ.hom.app (op V)).hom ((Hb.map b.op).hom.baseChange ℂ y) =
      (Hc.map b.op).hom ((Θ.hom.app (op U)).hom y) := fun y =>
    congrArg (fun f => ModuleCat.Hom.hom f y) (Θ.hom.naturality b.op)
  have key : (fun j => μ V ((Θ.hom.app (op V)).hom (TensorProduct.piRight k ℂ ℂ
      (fun _ : I => Hb.obj (op V)) (((complexPiPresheaf Hb I).map b.op).hom.hom x) j))) =
      fun j => DirectSum.lmap (fun χ => τ χ (MulOpposite.unop b.hom.element)⁻¹)
        (μ U ((Θ.hom.app (op U)).hom
          (TensorProduct.piRight k ℂ ℂ (fun _ : I => Hb.obj (op U)) x j))) := by
    funext j
    have hpi := piRight_baseChange_pi I (A := ℂ) (Hb.map b.op).hom x
    change μ V ((Θ.hom.app (op V)).hom (TensorProduct.piRight k ℂ ℂ (fun _ : I => Hb.obj (op V))
      ((LinearMap.pi fun j => (Hb.map b.op).hom ∘ₗ LinearMap.proj j).baseChange ℂ x) j)) = _
    rw [hpi]
    dsimp only
    rw [hΘ, hμ, Representation.directSum_apply]
  rw [complexPiLeg_apply, complexPiLeg_apply, key, piDirectSumToProd_lmap,
    Representation.directSum_apply]

omit [Module.Finite ℚ B] in
/-- If every `μ U` is injective, so is every `complexPiLeg`. -/
theorem complexPiLeg_injective (hinj : ∀ U, Function.Injective (μ U))
    (U : σ.SmallLevelCategory) : Function.Injective (complexPiLeg Hb Θ μ I U) := by
  have hΘ : Function.Injective (Θ.hom.app (op U)).hom :=
    Function.LeftInverse.injective (g := (Θ.inv.app (op U)).hom) fun y =>
      congrArg (fun f => ModuleCat.Hom.hom f y) (Θ.hom_inv_id_app (op U))
  intro x x' h
  rw [complexPiLeg_apply, complexPiLeg_apply] at h
  apply (TensorProduct.piRight k ℂ ℂ fun _ : I => Hb.obj (op U)).injective
  funext j
  exact hΘ (hinj U (congrFun (piDirectSumToProd_injective (R := ℂ) I N h) j))

omit [Module.Finite ℚ B] in
/-- If every summand vector `lof χ n` lies in the image of some `μ U`, the images of the maps
`complexPiLeg` span `⨁ (j, χ), N χ`. -/
theorem iSup_range_complexPiLeg
    (hspan : ∀ (χ : X) (n : N χ), ∃ (U : σ.SmallLevelCategory) (y : Hc.obj (op U)),
      μ U y = DirectSum.lof ℂ X N χ n) :
    ⨆ U, LinearMap.range (complexPiLeg Hb Θ μ I U) = ⊤ := by
  suffices h : ∀ m, m ∈ ⨆ U, LinearMap.range (complexPiLeg Hb Θ μ I U) from
    eq_top_iff.mpr fun m _ => h m
  intro m
  induction m using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of p n =>
    obtain ⟨U, y, hy⟩ := hspan p.2 n
    let t : ℂ ⊗[k] Hb.obj (op U) := (Θ.inv.app (op U)).hom y
    have hy' : (Θ.hom.app (op U)).hom t = y :=
      congrArg (fun f => ModuleCat.Hom.hom f y) (Θ.inv_hom_id_app (op U))
    refine Submodule.mem_iSup_of_mem U ⟨(TensorProduct.piRight k ℂ ℂ
      fun _ : I => Hb.obj (op U)).symm (Pi.single p.1 t), ?_⟩
    have h : (fun j => μ U ((Θ.hom.app (op U)).hom
        ((Pi.single p.1 t : I → ℂ ⊗[k] Hb.obj (op U)) j))) =
        Pi.single p.1 (DirectSum.lof ℂ X N p.2 n) := by
      funext j
      by_cases hj : j = p.1
      · subst hj
        rw [Pi.single_eq_same, Pi.single_eq_same, hy', hy]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
        exact (congrArg (μ U) (map_zero (Θ.hom.app (op U)).hom)).trans (map_zero (μ U))
    change piDirectSumToProd (R := ℂ) I N (fun j => μ U ((Θ.hom.app (op U)).hom
      (TensorProduct.piRight k ℂ ℂ (fun _ : I => Hb.obj (op U))
        ((TensorProduct.piRight k ℂ ℂ fun _ : I => Hb.obj (op U)).symm (Pi.single p.1 t)) j))) = _
    rw [LinearEquiv.apply_symm_apply, h, piDirectSumToProd_single_lof, DirectSum.lof_eq_of]
  | add x y hx hy => exact Submodule.add_mem _ hx hy

omit [Fintype I] [DecidableEq I] in
include Θ hμ in
/-- **Complexified finite powers of a presheaf.** Assume that sufficiently small levels exist.
Let `Θ : ℂ ⊗_k H ≅ H'` be an isomorphism of presheaves on the sufficiently small levels, and
`μ U : H'(U) → ⨁ χ, N χ` injective maps that transform under every transporter by the action `τ`
of its ordinary element and whose images contain every summand vector. Then for finite `I` such
that the presheaf `complexPiPresheaf H I : U ↦ ℂ ⊗_k (I → H(U))` is level-trivial (`hF`), its
tower is isomorphic, as a representation of `G(A_f)`, to `⨁ (j, χ) : I × X, N χ` with the
action `τ χ` on the summand `(j, χ)`. -/
theorem nonempty_complexPiPresheaf_towerEquiv [Finite I]
    [Nonempty σ.SmallLevelCategory]
    (hF : IsLevelTrivial (complexPiPresheaf Hb I)) (hinj : ∀ U, Function.Injective (μ U))
    (hspan : ∀ (χ : X) (n : N χ), ∃ (U : σ.SmallLevelCategory) (y : Hc.obj (op U)),
      μ U y = DirectSum.lof ℂ X N χ n) :
    Nonempty ((towerAction (complexPiPresheaf Hb I) hF).V.representation.Equiv
      (Representation.directSum fun p : I × X => τ p.2)) := by
  classical
  have := Fintype.ofFinite I
  exact ⟨towerEquivOfLegs (complexPiPresheaf Hb I) hF _ (complexPiLeg Hb Θ μ I)
    (complexPiLeg_map Hb Θ τ μ hμ I) (complexPiLeg_injective Hb Θ μ I hinj)
    (iSup_range_complexPiLeg Hb Θ μ I hspan)⟩

end Complexified

end Langlands.Shimura.SmallLevelGaloisTower

