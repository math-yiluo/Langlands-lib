import Langlands.Ngo.Hitchin.FixedCharacters
import Langlands.GroupScheme.FixedWeil
import Langlands.GroupScheme.AffinePoints
import Langlands.AbelianScheme.KernelBaseChange

/-! # Affine points of the fixed group over an affine base

Over an affine base `Spec R → Y` whose pulled back cover is `Spec B`, the algebra points of
the base changed fixed group `Q.fixedGroup (E.inducedAction σ D b ρ)` are identified with the
fixed Weil points `FixedWeil.points ρB (contragredient e ρ)` of the contragredient lattice
along `R → B`, naturally in the algebra. -/

noncomputable section
universe u w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

section Congr
variable {X : Type*} [AddCommGroup X] {K : Type*} [Group K] (τ : K →* (X ≃ₗ[ℤ] X))
  {N₁ N₂ : Type*} [CommGroup N₁] [CommGroup N₂] (f : N₁ ≃* N₂)
  {b₁ : K → (N₁ →* N₁)} {b₂ : K → (N₂ →* N₂)}

/-- Equivariant characters transported along an equivariant isomorphism of values. -/
def fixedHomsCongr (hf : ∀ k y, f (b₁ k y) = b₂ k (f y)) :
    FixedWeil.Induction.fixedHoms τ b₁ ≃* FixedWeil.Induction.fixedHoms τ b₂ where
  toFun χ := ⟨f.toMonoidHom.comp χ.1, fun k x => by
    change f (χ.1 _) = b₂ k (f (χ.1 _))
    rw [χ.2 k x, hf]⟩
  invFun χ := ⟨f.symm.toMonoidHom.comp χ.1, fun k x => by
    change f.symm (χ.1 _) = b₁ k (f.symm (χ.1 _))
    apply f.injective
    rw [MulEquiv.apply_symm_apply, χ.2 k x, hf, MulEquiv.apply_symm_apply]⟩
  left_inv χ := Subtype.ext (MonoidHom.ext fun x => f.symm_apply_apply (χ.1 x))
  right_inv χ := Subtype.ext (MonoidHom.ext fun x => f.apply_symm_apply (χ.1 x))
  map_mul' χ ψ := Subtype.ext (MonoidHom.ext fun x => map_mul f (χ.1 x) (ψ.1 x))

theorem fixedHomsCongr_apply (hf : ∀ k y, f (b₁ k y) = b₂ k (f y))
    (χ : FixedWeil.Induction.fixedHoms τ b₁) (x : Multiplicative X) :
    (fixedHomsCongr τ f hf χ).1 x = f (χ.1 x) := rfl

end Congr

section Affine
variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {b₀ : Spec (CommRingCat.of R) ⟶ Y} {q : Spec (CommRingCat.of B) ⟶ Z}
  (h : IsPullback q (Spec.map (CommRingCat.ofHom (algebraMap R B))) p b₀)

variable (b₀) in
/-- The test over `Y` given by an algebra over the affine base. -/
abbrev algebraTest (A : CommAlgCat.{u} (CommRingCat.of R)) : Over Y :=
  (Over.map b₀).obj ((algSpec (CommRingCat.of R)).obj (op A))

include h in
/-- Over an algebra `A`, the pulled back cover is the spectrum of `B ⊗[R] A`. -/
theorem isPullback_tensor (A : CommAlgCat.{u} (CommRingCat.of R)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : A →+* B ⊗[R] A)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[R] A)) ≫ q)
      (Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ b₀) p := by
  have h' := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R B A)
  exact (h'.paste_horiz h).flip

/-- The pulled back cover of an algebra test as a spectrum. -/
def tensorIso (A : CommAlgCat.{u} (CommRingCat.of R)) :
    Spec (CommRingCat.of (B ⊗[R] A)) ≅ ((Over.pullback p).obj (algebraTest b₀ A)).left :=
  (isPullback_tensor h A).isoPullback

/-- The first projection of `tensorIso` is the structure map to `Spec A`. -/
@[reassoc] theorem tensorIso_hom_fst (A : CommAlgCat.{u} (CommRingCat.of R)) :
    (tensorIso h A).hom ≫ pullback.fst (algebraTest b₀ A).hom p =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : A →+* B ⊗[R] A)) :=
  (isPullback_tensor h A).isoPullback_hom_fst

/-- The second projection of `tensorIso` factors through `Spec B`. -/
@[reassoc] theorem tensorIso_hom_snd (A : CommAlgCat.{u} (CommRingCat.of R)) :
    (tensorIso h A).hom ≫ pullback.snd (algebraTest b₀ A).hom p =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[R] A)) ≫ q :=
  (isPullback_tensor h A).isoPullback_hom_snd

/-- Global functions on the pulled back cover of an algebra test. -/
def tensorSections (A : CommAlgCat.{u} (CommRingCat.of R)) :
    Γ(((Over.pullback p).obj (algebraTest b₀ A)).left, ⊤) ≃+* B ⊗[R] A :=
  (Scheme.Γ.mapIso (tensorIso h A).op ≪≫
    (Scheme.ΓSpecIso (CommRingCat.of (B ⊗[R] A)) :
      Scheme.Γ.obj (op (Spec (CommRingCat.of (B ⊗[R] A)))) ≅ _)).commRingCatIsoToRingEquiv

/-- `tensorSections` is pullback along `tensorIso` followed by `ΓSpecIso`. -/
theorem tensorSections_apply (A : CommAlgCat.{u} (CommRingCat.of R))
    (x : Γ(((Over.pullback p).obj (algebraTest b₀ A)).left, ⊤)) :
    tensorSections h A x =
      (Scheme.ΓSpecIso (CommRingCat.of (B ⊗[R] A))).hom ((tensorIso h A).hom.appTop x) :=
  rfl

/-- Pullback of global functions along a map of spectra is the ring map. -/
theorem ΓSpecIso_appTop {S S' : CommRingCat.{u}} (φ : S ⟶ S') (x : Γ(Spec S, ⊤)) :
    (Scheme.ΓSpecIso S').hom ((Spec.map φ).appTop x) = φ ((Scheme.ΓSpecIso S).hom x) := by
  exact congrArg (fun k => k.hom x) (Scheme.ΓSpecIso_naturality φ)

/-- If a self-map of the pulled back cover corresponds to a ring map of `B ⊗[R] A`, the
global functions transform accordingly. -/
theorem tensorSections_comp {A C : CommAlgCat.{u} (CommRingCat.of R)}
    (k : ((Over.pullback p).obj (algebraTest b₀ C)).left ⟶
      ((Over.pullback p).obj (algebraTest b₀ A)).left)
    (φ : B ⊗[R] A →+* B ⊗[R] C)
    (hk : (tensorIso h C).hom ≫ k = Spec.map (CommRingCat.ofHom φ) ≫ (tensorIso h A).hom)
    (x : Γ(((Over.pullback p).obj (algebraTest b₀ A)).left, ⊤)) :
    tensorSections h C (k.appTop x) = φ (tensorSections h A x) := by
  rw [tensorSections_apply, tensorSections_apply]
  have := congrArg (fun m => m.appTop x) hk
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
  rw [this, ΓSpecIso_appTop]
  rfl

variable {G : Type u} [Group G] (σ : G →* Aut (Over.mk p)) (ρB : G →* (B →ₐ[R] B))
  (hρ : ∀ g, Spec.map (CommRingCat.ofHom (ρB g).toRingHom) ≫ q = q ≫ (σ g⁻¹).asIso.hom.left)

local instance deck_isIso'' (g : G) : IsIso (σ g).asIso.hom.left :=
  inferInstanceAs (IsIso (((Over.forget _).mapIso (σ g).asIso).hom))

include hρ in
/-- Under `tensorIso`, the deck transformation of `σ g⁻¹` on the pulled back cover is the
spectrum of `ρB g ⊗ id_A`. -/
theorem tensorIso_deck (A : CommAlgCat.{u} (CommRingCat.of R)) (g : G) :
    (tensorIso h A).hom ≫
        UnitRestriction.deckTest (σ g⁻¹).asIso.hom.left (Over.w _) (algebraTest b₀ A) =
      Spec.map (CommRingCat.ofHom (FixedWeil.act ρB A g).toRingHom) ≫ (tensorIso h A).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, UnitRestriction.deckTest_fst, Category.assoc]
    erw [tensorIso_hom_fst h A]
    rw [← Spec.map_comp]
    congr 1
    ext a
    simp [FixedWeil.act]
  · rw [Category.assoc, UnitRestriction.deckTest_snd, Category.assoc]
    erw [tensorIso_hom_snd_assoc h A, tensorIso_hom_snd h A]
    rw [← hρ, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2

include hρ in
/-- Under `tensorSections`, pullback along the deck transformation of `σ g⁻¹` is
`ρB g ⊗ id_A`. -/
theorem tensorSections_deck (A : CommAlgCat.{u} (CommRingCat.of R)) (g : G)
    (x : Γ(((Over.pullback p).obj (algebraTest b₀ A)).left, ⊤)) :
    tensorSections h A
        ((UnitRestriction.deckTest (σ g⁻¹).asIso.hom.left (Over.w _) (algebraTest b₀ A)).appTop x) =
      FixedWeil.act ρB A g (tensorSections h A x) :=
  tensorSections_comp h _ (FixedWeil.act ρB A g).toRingHom (tensorIso_deck h σ ρB hρ A g) x

/-- Under `tensorIso`, the map of pulled back covers induced by `f : A ⟶ C` is the spectrum
of `id_B ⊗ f`. -/
theorem tensorIso_natural {A C : CommAlgCat.{u} (CommRingCat.of R)} (f : A ⟶ C) :
    (tensorIso h C).hom ≫
        ((Over.pullback p).map ((Over.map b₀).map ((algSpec (CommRingCat.of R)).map f.op))).left =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.lTensor (S := B) B f.hom).toRingHom) ≫ (tensorIso h A).hom := by
  apply pullback.hom_ext
  · have e : ((Over.pullback p).map
          ((Over.map b₀).map ((algSpec (CommRingCat.of R)).map f.op))).left ≫
          pullback.fst (algebraTest b₀ A).hom p =
        pullback.fst (algebraTest b₀ C).hom p ≫
          ((Over.map b₀).map ((algSpec (CommRingCat.of R)).map f.op)).left :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, e, Category.assoc, tensorIso_hom_fst_assoc h C, tensorIso_hom_fst h A]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  · have e : ((Over.pullback p).map
          ((Over.map b₀).map ((algSpec (CommRingCat.of R)).map f.op))).left ≫
          pullback.snd (algebraTest b₀ A).hom p = pullback.snd (algebraTest b₀ C).hom p :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, e, Category.assoc, tensorIso_hom_snd h C, tensorIso_hom_snd h A,
      ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext c
    simp

/-- Under `tensorSections`, pullback along the map induced by `f : A ⟶ C` is `id_B ⊗ f`. -/
theorem tensorSections_natural {A C : CommAlgCat.{u} (CommRingCat.of R)} (f : A ⟶ C)
    (x : Γ(((Over.pullback p).obj (algebraTest b₀ A)).left, ⊤)) :
    tensorSections h C
        (((Over.pullback p).map
          ((Over.map b₀).map ((algSpec (CommRingCat.of R)).map f.op))).left.appTop x) =
      Algebra.TensorProduct.lTensor (S := B) B f.hom (tensorSections h A x) :=
  tensorSections_comp h _ _ (tensorIso_natural h f) x

variable [Fintype G] {J K V : CommGroupScheme Y} {I : Type w} [Fintype I]
  {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  (E : UnitRestriction p J) (D : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (e : M ≃ₗ[ℤ] Module.Dual ℤ N) (ρ : Representation ℤ G N)
  (Q : PowerCoordinates K V G)

variable (b₀) in
/-- The fixed group of the induced action, base changed to the affine base. -/
abbrev affineFixedGroup : GroupScheme (Spec (CommRingCat.of R)) :=
  (GroupScheme.baseChange b₀).obj (Q.fixedGroup (E.inducedAction σ D b ρ)).toGrp

omit [Fintype G] in
/-- The fixed Weil points are the equivariant characters for the diagonal action. -/
theorem points_eq_fixedHoms (A : CommAlgCat.{u} (CommRingCat.of R)) :
    FixedWeil.points ρB (contragredient e ρ) A =
      FixedWeil.Induction.fixedHoms (contragredient e ρ)
        (fun g => Units.map (FixedWeil.act ρB A g).toMonoidHom) :=
  Subgroup.ext fun _ => Iff.rfl

include hρ in
/-- Points of the base changed fixed group with coefficients in an algebra `A` over the
affine base are the fixed Weil points of the contragredient lattice over `B ⊗[R] A`. -/
def affineFixedPoints (A : CommAlgCat.{u} (CommRingCat.of R)) :
    (affineFixedGroup b₀ σ E D b ρ Q).affinePoints A ≃*
      FixedWeil.points ρB (contragredient e ρ) A :=
  (baseChangePointsEquiv b₀ _ ((algSpec (CommRingCat.of R)).obj (op A))).trans
    ((fixedCharacters E σ D b e ρ Q (algebraTest b₀ A)).trans
      ((fixedHomsCongr (contragredient e ρ) (Units.mapEquiv (tensorSections h A).toMulEquiv)
        (b₁ := deckUnits σ (algebraTest b₀ A))
        (b₂ := fun g => Units.map (FixedWeil.act ρB A g).toMonoidHom)
        (fun g x => Units.ext (tensorSections_deck h σ ρB hρ A g x.val))).trans
        (MulEquiv.subgroupCongr (points_eq_fixedHoms ρB e ρ A).symm)))

/-- The character of an algebra point is the character of its adjoint point, read through
`tensorSections`. -/
theorem affineFixedPoints_apply (A : CommAlgCat.{u} (CommRingCat.of R))
    (x : (affineFixedGroup b₀ σ E D b ρ Q).affinePoints A) (m : Multiplicative M) :
    ((affineFixedPoints h σ ρB hρ E D b e ρ Q A x).1 m : B ⊗[R] A) =
      tensorSections h A (characterPoints E D b e (algebraTest b₀ A)
        (baseChangePointsEquiv b₀ _ ((algSpec (CommRingCat.of R)).obj (op A)) x ≫
          (CommGroupScheme.groupHom
            (Q.fixedInclusion (E.inducedAction σ D b ρ))).hom.hom) m : _) :=
  rfl

/-- `affineFixedPoints` is natural in the algebra. -/
theorem affineFixedPoints_natural {A C : CommAlgCat.{u} (CommRingCat.of R)} (f : A ⟶ C)
    (x : (affineFixedGroup b₀ σ E D b ρ Q).affinePoints A) :
    affineFixedPoints h σ ρB hρ E D b e ρ Q C
        ((affineFixedGroup b₀ σ E D b ρ Q).affinePointMap f x) =
      FixedWeil.map ρB (contragredient e ρ) f (affineFixedPoints h σ ρB hρ E D b e ρ Q A x) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro m
  apply Units.ext
  change ((affineFixedPoints h σ ρB hρ E D b e ρ Q C _).1 m : B ⊗[R] C) =
    Algebra.TensorProduct.lTensor (S := B) B f.hom
      ((affineFixedPoints h σ ρB hρ E D b e ρ Q A x).1 m : B ⊗[R] A)
  rw [affineFixedPoints_apply, affineFixedPoints_apply, GroupScheme.affinePointMap_apply,
    baseChangePointsEquiv_naturality, Category.assoc, characterPoints_natural]
  exact tensorSections_natural h f _

/-- The algebra-point functor of the base changed fixed group is the fixed Weil restriction
of the contragredient lattice along `R → B`. -/
def affineFixedPointIso :
    GroupScheme.affinePointFunctor (affineFixedGroup b₀ σ E D b ρ Q) ≅
      FixedWeil.pointFunctor ρB (contragredient e ρ) :=
  NatIso.ofComponents (fun A => (affineFixedPoints h σ ρB hρ E D b e ρ Q A).toGrpIso)
    (fun f => by
      ext x
      exact affineFixedPoints_natural h σ ρB hρ E D b e ρ Q f x)

end Affine

end Langlands.Ngo.Hitchin
