import Langlands.Ngo.Nonstandard.DiagonalGerms

/-! # Linear cap operators from natural pairings of sections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

/-- Both inputs of a cap pairing on sections admit the action of a
coefficient function with values in a finite intermediate field. -/
def IsCapPairing {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} (T M N : Modules ℓ X)
    (b : T.X.obj ⊗ M.X.obj ⟶ N.X.obj) : Prop :=
  ∀ (c : PadicAlgCl.finiteIntermediateFieldValued ℓ X) (U : X.ProEt)
    (v : T.X.obj.obj (op U)) (w : M.X.obj.obj (op U)),
    let act := fun P : Modules ℓ X => ((coefficientFunctionAction ℓ X c).app P).hom.hom.app (op U)
    b.app (op U) (act T v ⊗ₜ[ℤ] w) = act N (b.app (op U) (v ⊗ₜ[ℤ] w)) ∧
    b.app (op U) (v ⊗ₜ[ℤ] act M w) = act N (b.app (op U) (v ⊗ₜ[ℤ] w))

namespace IsCapPairing

section Additive

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

private abbrev additiveFiber (x : X) :=
  fiber ℓ X x ⋙ forget₂ _ Ab.{u + 1}

private abbrev stalk (x : X) :=
  Mod.forget (coeff ℓ X) ⋙ (residueProEtalePoint X x).sheafFiber (A := Ab.{u + 1})

private theorem compare (x : X) :
    ∃ e : stalk ℓ X x ≅ additiveFiber ℓ X x,
      ∀ (M : Modules ℓ X) (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U),
        (residueProEtalePoint X x).toPresheafFiber U a M.X.obj ≫ e.hom.app M =
          condensedQbarGerm ℓ X x M U a := by
  obtain ⟨e, he⟩ := proEtaleGeometricEvaluation Ab.{u + 1} X
    (AlgebraicClosure (X.residueField x)) (geometricPoint X x)
  refine ⟨Functor.isoWhiskerLeft (Mod.forget (coeff ℓ X)) e ≪≫ geometricFiberForgetIso ℓ X x, ?_⟩
  intro M U a
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app]
  exact congrArg (· ≫ (geometricFiberForgetIso ℓ X x).hom.app M) (he M.X U a.down) |>.trans
    (Category.assoc _ _ _)

private theorem germ_map (x : X) {M N : Modules ℓ X} (h : M ⟶ N)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U) :
    condensedQbarGerm ℓ X x M U a ≫ (forget₂ _ Ab.{u + 1}).map ((fiber ℓ X x).map h) =
      h.hom.hom.app (op U) ≫ condensedQbarGerm ℓ X x N U a := by
  obtain ⟨e, he⟩ := compare ℓ X x
  erw [← he, ← he, Category.assoc]
  refine (congrArg ((residueProEtalePoint X x).toPresheafFiber U a M.X.obj ≫ ·)
    (e.hom.naturality h).symm).trans ?_
  erw [← Category.assoc, ← Category.assoc (h.hom.hom.app _)]
  exact congrArg (· ≫ e.hom.app N)
    ((residueProEtalePoint X x).toPresheafFiber_naturality h.hom.hom U a)

private theorem stalk_pair (x : X) {P Q R : X.ProEtᵒᵖ ⥤ Ab.{u + 1}} (b : P ⊗ Q ⟶ R) :
    let p := residueProEtalePoint X x
    ∃ d : p.presheafFiber.obj P ⊗ p.presheafFiber.obj Q ⟶ p.presheafFiber.obj R,
      ∀ (U : X.ProEt) (a : p.fiber.obj U),
        (p.toPresheafFiber U a P ⊗ₘ p.toPresheafFiber U a Q) ≫ d =
          b.app (op U) ≫ p.toPresheafFiber U a R := by
  intro p
  refine ⟨Functor.LaxMonoidal.μ p.presheafFiber P Q ≫ p.presheafFiber.map b, ?_⟩
  intro U a
  rw [← Category.assoc, p.tensorHom_comp_toPresheafFiber_μ]
  exact p.toPresheafFiber_naturality b U a

private theorem fiber_pair (x : X) (T M N : Modules ℓ X) (b : T.X.obj ⊗ M.X.obj ⟶ N.X.obj) :
    let F := additiveFiber ℓ X x
    ∃ d : F.obj T ⊗ F.obj M ⟶ F.obj N,
      ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U),
        (condensedQbarGerm ℓ X x T U a ⊗ₘ condensedQbarGerm ℓ X x M U a) ≫ d =
          b.app (op U) ≫ condensedQbarGerm ℓ X x N U a := by
  obtain ⟨e, he⟩ := compare ℓ X x
  obtain ⟨d, hd⟩ := stalk_pair X x b
  refine ⟨(e.inv.app T ⊗ₘ e.inv.app M) ≫ d ≫ e.hom.app N, ?_⟩
  intro U a
  erw [← he, ← he, ← he, ← Category.assoc, tensorHom_comp_tensorHom, Category.assoc,
    e.hom_inv_id_app, Category.comp_id, Category.assoc, e.hom_inv_id_app, Category.comp_id,
    ← Category.assoc, hd, Category.assoc]

private def element (x : X) (M : Modules ℓ X)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
    (m : M.X.obj.obj (op U)) : (fiber ℓ X x).obj M :=
  condensedQbarGerm ℓ X x M U a m

private theorem scalar [TopologicalSpace.NoetherianSpace X] (x : X) (M : Modules ℓ X)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
    (r : PadicAlgCl.finiteIntermediateFieldValued ℓ X) (m : M.X.obj.obj (op U)) :
    element ℓ X x M U a
        (((coefficientFunctionAction ℓ X r).app M).hom.hom.app (op U) m) =
      r.1 x • element ℓ X x M U a m := by
  have h := (germ_map ℓ X x ((coefficientFunctionAction ℓ X r).app M) U a).symm
  rw [(condensedQbarFiberScalars ℓ X).1 r x M] at h
  exact ConcreteCategory.congr_hom h m

private lemma exists_scalar (r : PadicAlgCl ℓ) (x : X) :
    ∃ a : PadicAlgCl.finiteIntermediateFieldValued ℓ X, a.1 x = r := by
  have hr : _root_.IsIntegral ℚ_[ℓ] r := Algebra.IsIntegral.isIntegral r
  exact ⟨⟨ContinuousMap.const _ r,
      ⟨IntermediateField.adjoin ℚ_[ℓ] {r}, IntermediateField.adjoin.finiteDimensional hr,
        fun _ => IntermediateField.subset_adjoin ℚ_[ℓ] _ (Set.mem_singleton r)⟩⟩, rfl⟩

end Additive

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {T M N : Modules ℓ X} {b : T.X.obj ⊗ M.X.obj ⟶ N.X.obj}

/-- The unique bilinear map on fibres evaluated by a section pairing. -/
theorem exists_unique (hb : IsCapPairing T M N b) (x : X) :
    ∃! B : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj M →ₗ[PadicAlgCl ℓ]
      (fiber ℓ X x).obj N,
      ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
        (p : T.X.obj.obj (op U)) (q : M.X.obj.obj (op U)),
        B (condensedQbarGerm ℓ X x T U a p) (condensedQbarGerm ℓ X x M U a q) =
          condensedQbarGerm ℓ X x N U a (b.app (op U) (p ⊗ₜ[ℤ] q)) := by
  obtain ⟨d, hd⟩ := fiber_pair ℓ X x T M N b
  let D : (fiber ℓ X x).obj T → (fiber ℓ X x).obj M → (fiber ℓ X x).obj N :=
    fun v w => d (v ⊗ₜ[ℤ] w)
  have hD (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
      (p : T.X.obj.obj (op U)) (q : M.X.obj.obj (op U)) :
      D (element ℓ X x T U a p) (element ℓ X x M U a q) =
        element ℓ X x N U a (b.app (op U) (p ⊗ₜ[ℤ] q)) :=
    ConcreteCategory.congr_hom (hd U a) (p ⊗ₜ[ℤ] q)
  have hlin (r : PadicAlgCl ℓ) (v : (fiber ℓ X x).obj T) (w : (fiber ℓ X x).obj M) :
      D (r • v) w = r • D v w ∧ D v (r • w) = r • D v w := by
    obtain ⟨c, rfl⟩ := exists_scalar ℓ X r x
    obtain ⟨U, a, p, q, hv, hw⟩ := exists_common_germs x T M v w
    change element ℓ X x T U a p = v at hv
    change element ℓ X x M U a q = w at hw
    subst v w
    have h := hb c U p q
    have hs := scalar ℓ X x N U a c (b.app (op U) (p ⊗ₜ[ℤ] q))
    constructor
    · rw [← scalar ℓ X x T U a c p, hD, hD]
      exact (congrArg (element ℓ X x N U a) h.1).trans hs
    · rw [← scalar ℓ X x M U a c q, hD, hD]
      exact (congrArg (element ℓ X x N U a) h.2).trans hs
  have h₁ : ∀ v w z, D (v + w) z = D v z + D w z := by
    intro v w z
    dsimp only [D]
    erw [TensorProduct.add_tmul, map_add]
  have h₂ : ∀ v w z, D v (w + z) = D v w + D v z := by
    intro v w z
    dsimp only [D]
    erw [TensorProduct.tmul_add, map_add]
  let B := LinearMap.mk₂ (PadicAlgCl ℓ) D h₁ (fun r v w => (hlin r v w).1)
    h₂ (fun r v w => (hlin r v w).2)
  refine ⟨B, fun U a p q => hD U a p q, ?_⟩
  intro C hC
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  obtain ⟨U, a, p, q, rfl, rfl⟩ := exists_common_germs x T M v w
  exact (hC U a p q).trans (hD U a p q).symm

section Total

variable (A : Db ℓ X) (T : Modules ℓ X)
    (pair : ∀ m : ℤ, T.X.obj ⊗ ((ordinary ℓ X m).obj A).X.obj ⟶
      ((ordinary ℓ X (m - 1)).obj A).X.obj)

/-- A fixed family of pairings computes the operators in all degrees at `x`. -/
def Computes (x : X) (D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ]
    Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)) : Prop :=
  ∀ m : ℤ, let H := fun i => (ordinary ℓ X i).obj A
    ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
      (p : T.X.obj.obj (op U)) (q : (H m).X.obj.obj (op U)),
    D (condensedQbarGerm ℓ X x T U a p)
      (DirectSum.of (stalkSpace ℓ A x) m (condensedQbarGerm ℓ X x (H m) U a q)) =
      DirectSum.of (stalkSpace ℓ A x) (m - 1)
        (condensedQbarGerm ℓ X x (H (m - 1)) U a ((pair m).app (op U) (p ⊗ₜ[ℤ] q)))

variable {A T pair}

omit [TopologicalSpace.NoetherianSpace X] in
theorem Computes.germs {x : X} {D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ]
    Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)} (h : Computes A T pair x D) :
    HasLinearCapsOnGerms x A D :=
  fun m => ⟨pair m, h m⟩

/-- Simultaneous realization on the graded stalk, unique for the specified pairings. -/
theorem exists_unique_total
    (h : ∀ m : ℤ, IsCapPairing T ((ordinary ℓ X m).obj A)
      ((ordinary ℓ X (m - 1)).obj A) (pair m)) (x : X) :
    ∃! D, Computes A T pair x D := by
  choose B hB using fun m => ((h m).exists_unique x).exists
  let E := fun m : ℤ => (LinearMap.compRight (PadicAlgCl ℓ)
    (DirectSum.lof (PadicAlgCl ℓ) ℤ (stalkSpace ℓ A x) (m - 1))).comp (B m).flip
  let D := (DirectSum.toModule (PadicAlgCl ℓ) ℤ _ E).flip
  have hd : Computes A T pair x D := by
    intro m H U a p q
    refine (congrArg (fun f : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] stalkTotal ℓ A x =>
        f (condensedQbarGerm ℓ X x T U a p))
      (DirectSum.toModule_lof (PadicAlgCl ℓ) (φ := E) m
        (condensedQbarGerm ℓ X x (H m) U a q))).trans ?_
    exact congrArg (DirectSum.of (stalkSpace ℓ A x) (m - 1)) (hB m U a p q)
  refine ⟨D, hd, ?_⟩
  intro C hc
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  induction w using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add w z hw hz => rw [map_add, map_add, hw, hz]
  | of m w =>
    obtain ⟨U, a, p, q, rfl, rfl⟩ := exists_common_germs x T ((ordinary ℓ X m).obj A) v w
    exact (hc m U a p q).trans (hd m U a p q).symm

end Total
end IsCapPairing
end Langlands.Ngo.Nonstandard
