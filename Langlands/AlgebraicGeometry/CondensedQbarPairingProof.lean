import Langlands.AlgebraicGeometry.CondensedQbarPairing
import Langlands.AlgebraicGeometry.CondensedQbarSpecializationUnitProof
import Langlands.AlgebraicGeometry.CondensedQbarFiberScalarsProof
import Langlands.AlgebraicGeometry.ProEtaleGeometricEvaluationProof
import Mathlib.CategoryTheory.Sites.Point.Monoidal

/-! # Alternating pairings on geometric fibres -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj TensorProduct

namespace Langlands.AlgebraicGeometry

namespace FiberPairing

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

private theorem represent (x : X) (M : Modules ℓ X) (v w : (fiber ℓ X x).obj M) :
    ∃ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
      (m n : M.X.obj.obj (op U)),
      condensedQbarGerm ℓ X x M U a m = v ∧ condensedQbarGerm ℓ X x M U a n = w := by
  obtain ⟨e, he⟩ := compare ℓ X x
  obtain ⟨U, a, m, n, hm, hn⟩ :=
    (residueProEtalePoint X x).toPresheafFiber_jointly_surjective₂
      (P := M.X.obj) (e.inv.app M v) (e.inv.app M w)
  refine ⟨U, a, m, n, ?_, ?_⟩
  · rw [← he]
    exact (congrArg (fun q => e.hom.app M q) hm).trans
      (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (e.inv_hom_id_app M)) v)
  · rw [← he]
    exact (congrArg (fun q => e.hom.app M q) hn).trans
      (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (e.inv_hom_id_app M)) w)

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

private theorem stalk_tensor (x : X) {P Q : X.ProEtᵒᵖ ⥤ Ab.{u + 1}} (b : P ⊗ P ⟶ Q) :
    let p := residueProEtalePoint X x
    ∃ T : p.presheafFiber.obj P ⊗ p.presheafFiber.obj P ⟶ p.presheafFiber.obj Q,
      ∀ (U : X.ProEt) (a : p.fiber.obj U),
        (p.toPresheafFiber U a P ⊗ₘ p.toPresheafFiber U a P) ≫ T =
          b.app (op U) ≫ p.toPresheafFiber U a Q := by
  intro p
  refine ⟨Functor.LaxMonoidal.μ p.presheafFiber P P ≫ p.presheafFiber.map b, ?_⟩
  intro U a
  rw [← Category.assoc, p.tensorHom_comp_toPresheafFiber_μ]
  exact p.toPresheafFiber_naturality b U a

private theorem fiber_tensor (x : X) (M N : Modules ℓ X) (b : M.X.obj ⊗ M.X.obj ⟶ N.X.obj) :
    let V := (additiveFiber ℓ X x).obj M
    ∃ T : V ⊗ V ⟶ (additiveFiber ℓ X x).obj N,
      ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U),
        (condensedQbarGerm ℓ X x M U a ⊗ₘ condensedQbarGerm ℓ X x M U a) ≫ T =
          b.app (op U) ≫ condensedQbarGerm ℓ X x N U a := by
  obtain ⟨e, he⟩ := compare ℓ X x
  obtain ⟨T, hT⟩ := stalk_tensor X x b
  refine ⟨(e.inv.app M ⊗ₘ e.inv.app M) ≫ T ≫ e.hom.app N, ?_⟩
  intro U a
  erw [← he, ← he, ← Category.assoc, tensorHom_comp_tensorHom, Category.assoc, e.hom_inv_id_app,
    Category.comp_id, ← Category.assoc, hT, Category.assoc]

private theorem raw (x : X) (M N : Modules ℓ X) (b : M.X.obj ⊗ M.X.obj ⟶ N.X.obj)
    (c : (fiber ℓ X x).obj N ≃ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ) :
    ∃ B : (fiber ℓ X x).obj M → (fiber ℓ X x).obj M → PadicAlgCl ℓ,
      (∀ v w z, B (v + w) z = B v z + B w z) ∧
      (∀ v w z, B v (w + z) = B v w + B v z) ∧
      ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
        (m n : M.X.obj.obj (op U)),
        B (condensedQbarGerm ℓ X x M U a m) (condensedQbarGerm ℓ X x M U a n) =
          c (condensedQbarGerm ℓ X x N U a (b.app (op U) (m ⊗ₜ[ℤ] n))) := by
  obtain ⟨T, hT⟩ := fiber_tensor ℓ X x M N b
  refine ⟨fun v w => c (T (v ⊗ₜ[ℤ] w)), ?_, ?_, ?_⟩
  · intro v w z
    dsimp only
    erw [TensorProduct.add_tmul, map_add, map_add]
  · intro v w z
    dsimp only
    erw [TensorProduct.tmul_add, map_add, map_add]
  · intro U a m n
    apply congrArg c
    exact ConcreteCategory.congr_hom (hT U a) (m ⊗ₜ[ℤ] n)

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

private lemma value_eq (x : X) (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
    (m : (coeff ℓ X).obj.obj (op U)) :
    coefficientGermValue ℓ X x U a m =
      fiberRegularCoordinates ℓ X x
        (condensedQbarGerm ℓ X x (Mod.regular (coeff ℓ X)) U a m) := by
  unfold coefficientGermValue
  apply congrArg
  as_aux_lemma => rfl

private lemma coordinate_smul [TopologicalSpace.NoetherianSpace X] (x : X) (M : Modules ℓ X)
    (c : (fiber ℓ X x).obj M ≃ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
    (r : PadicAlgCl.finiteIntermediateFieldValued ℓ X) (m : M.X.obj.obj (op U)) :
    c (condensedQbarGerm ℓ X x M U a
      (((coefficientFunctionAction ℓ X r).app M).hom.hom.app (op U) m)) =
      r.1 x • c (condensedQbarGerm ℓ X x M U a m) :=
  (congrArg c (scalar ℓ X x M U a r m)).trans (map_smul c _ _)

private lemma coordinate_zero (x : X) (M : Modules ℓ X)
    (c : (fiber ℓ X x).obj M ≃ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U) :
    c (condensedQbarGerm ℓ X x M U a 0) = 0 := by
  have h := map_zero (condensedQbarGerm ℓ X x M U a).hom
  exact (congrArg c h).trans (map_zero c)

private theorem value_smul [TopologicalSpace.NoetherianSpace X] (x : X)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
    (r : PadicAlgCl.finiteIntermediateFieldValued ℓ X) (m : (coeff ℓ X).obj.obj (op U)) :
    coefficientGermValue ℓ X x U a
        (((coefficientFunctionAction ℓ X r).app (Mod.regular (coeff ℓ X))).hom.hom.app (op U) m) =
      r.1 x • coefficientGermValue ℓ X x U a m := by
  refine (value_eq ℓ X x U a _).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => r.1 x • z) (value_eq ℓ X x U a m).symm)
  exact coordinate_smul ℓ X x (Mod.regular (coeff ℓ X)) (fiberRegularCoordinates ℓ X x) U a r m

private theorem raw_coeff (x : X) (M : Modules ℓ X) (b : CondensedQbarPairing ℓ X M) :
    ∃ B : (fiber ℓ X x).obj M → (fiber ℓ X x).obj M → PadicAlgCl ℓ,
      (∀ v w z, B (v + w) z = B v z + B w z) ∧
      (∀ v w z, B v (w + z) = B v w + B v z) ∧
      ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
        (m n : M.X.obj.obj (op U)),
        B (element ℓ X x M U a m) (element ℓ X x M U a n) =
          coefficientGermValue ℓ X x U a (b.app (op U) (m ⊗ₜ[ℤ] n)) := by
  obtain ⟨B, hl, hr, h⟩ := raw ℓ X x M (Mod.regular (coeff ℓ X)) b (fiberRegularCoordinates ℓ X x)
  refine ⟨B, hl, hr, fun U a m n => ?_⟩
  exact (h U a m n).trans (value_eq ℓ X x U a _).symm

private theorem value_zero (x : X) (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U) :
    coefficientGermValue ℓ X x U a 0 = 0 := by
  refine (value_eq ℓ X x U a 0).trans ?_
  refine Eq.trans ?_ (coordinate_zero ℓ X x (Mod.regular (coeff ℓ X))
    (fiberRegularCoordinates ℓ X x) U a)
  apply congrArg
  as_aux_lemma => rfl

private lemma move (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
    (α : fiber ℓ X t ⟶ fiber ℓ X s) (hα : TransportsGeometricGerms ℓ X s t f α)
    (M : Modules ℓ X) (U : X.ProEt) (a : (residueProEtalePoint X t).fiber.obj U)
    (m : M.X.obj.obj (op U)) :
    α.app M (condensedQbarGerm ℓ X t M U a m) =
      condensedQbarGerm ℓ X s M U (f.hom.app U a) m :=
  ConcreteCategory.congr_hom (hα M U a) m

private lemma move_value (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
    (α : fiber ℓ X t ⟶ fiber ℓ X s) (hα : TransportsGeometricGerms ℓ X s t f α)
    (U : X.ProEt) (a : (residueProEtalePoint X t).fiber.obj U)
    (m : (coeff ℓ X).obj.obj (op U)) :
    coefficientGermValue ℓ X s U (f.hom.app U a) m = coefficientGermValue ℓ X t U a m := by
  have h := move ℓ X s t f α hα (Mod.regular (coeff ℓ X)) U a m
  refine (value_eq ℓ X s U (f.hom.app U a) m).trans ?_
  refine Eq.trans ?_ (value_eq ℓ X t U a m).symm
  refine (congrArg (fiberRegularCoordinates ℓ X s) h.symm).trans ?_
  refine Eq.trans ?_ (((condensedQbarSpecializationUnit ℓ X).2 s t f α hα
    (condensedQbarGerm ℓ X t (Mod.regular (coeff ℓ X)) U a m)).trans ?_)
  · apply congrArg
    as_aux_lemma => rfl
  · apply congrArg
    as_aux_lemma => rfl

private theorem linear [TopologicalSpace.NoetherianSpace X] (x : X) (M : Modules ℓ X)
    (b : CondensedQbarPairing ℓ X M) (hb : IsAlternatingCoefficientPairing ℓ X M b)
    (B : (fiber ℓ X x).obj M → (fiber ℓ X x).obj M → PadicAlgCl ℓ)
    (hB : ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
        (m n : M.X.obj.obj (op U)),
        B (element ℓ X x M U a m) (element ℓ X x M U a n) =
          coefficientGermValue ℓ X x U a (b.app (op U) (m ⊗ₜ[ℤ] n)))
    (r : PadicAlgCl ℓ) (v w : (fiber ℓ X x).obj M) :
    B (r • v) w = r • B v w ∧ B v (r • w) = r • B v w := by
  obtain ⟨c, rfl⟩ := exists_scalar ℓ X r x
  obtain ⟨U, a, m, n, hm, hn⟩ := represent ℓ X x M v w
  change element ℓ X x M U a m = v at hm
  change element ℓ X x M U a n = w at hn
  subst v w
  have h := hb.2 c U m n
  have hv := value_smul ℓ X x U a c (b.app (op U) (m ⊗ₜ[ℤ] n))
  constructor
  · rw [← scalar ℓ X x M U a c m, hB, hB]
    exact (congrArg (coefficientGermValue ℓ X x U a) h.1).trans hv
  · rw [← scalar ℓ X x M U a c n, hB, hB]
    exact (congrArg (coefficientGermValue ℓ X x U a) h.2).trans hv

private theorem exists_unique [TopologicalSpace.NoetherianSpace X] (M : Modules ℓ X)
    (b : CondensedQbarPairing ℓ X M) (hb : IsAlternatingCoefficientPairing ℓ X M b)
    (x : X) : ∃! B, IsGeometricFiberPairing ℓ X M b x B := by
  obtain ⟨B, hl, hr, hB⟩ := raw_coeff ℓ X x M b
  have h := linear ℓ X x M b hb B hB
  let C := LinearMap.mk₂ (PadicAlgCl ℓ) B hl (fun r v w => (h r v w).1)
    hr (fun r v w => (h r v w).2)
  have hC : IsGeometricFiberPairing ℓ X M b x C := fun U a m n => hB U a m n
  refine ⟨C, hC, ?_⟩
  intro D hD
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  obtain ⟨U, a, m, n, hm, hn⟩ := represent ℓ X x M v w
  subst v w
  exact (hD U a m n).trans (hC U a m n).symm

private theorem alternating (M : Modules ℓ X)
    (b : CondensedQbarPairing ℓ X M) (hb : IsAlternatingCoefficientPairing ℓ X M b)
    (x : X) (B : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X x).obj M))
    (hB : IsGeometricFiberPairing ℓ X M b x B) : B.IsAlt := by
  intro v
  obtain ⟨U, a, m, _, hm, _⟩ := represent ℓ X x M v v
  subst v
  exact (hB U a m m).trans
    ((congrArg (coefficientGermValue ℓ X x U a) (hb.1 U m)).trans (value_zero ℓ X x U a))

private theorem transport (M : Modules ℓ X) (b : CondensedQbarPairing ℓ X M)
    (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
    (α : fiber ℓ X t ⟶ fiber ℓ X s) (hα : TransportsGeometricGerms ℓ X s t f α)
    (B : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X s).obj M))
    (C : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X t).obj M))
    (hB : IsGeometricFiberPairing ℓ X M b s B) (hC : IsGeometricFiberPairing ℓ X M b t C)
    (v w : (fiber ℓ X t).obj M) : B (α.app M v) (α.app M w) = C v w := by
  obtain ⟨U, a, m, n, hm, hn⟩ := represent ℓ X t M v w
  subst v w
  have h := move ℓ X s t f α hα M U a
  refine (congrArg₂ (fun y z => B y z) (h m) (h n)).trans ?_
  exact (hB U (f.hom.app U a) m n).trans
    ((move_value ℓ X s t f α hα U a _).trans (hC U a m n).symm)

end FiberPairing

/-- Alternating coefficient pairings induce canonical forms preserved by transport of germs. -/
theorem condensedQbarPairing : CondensedQbarPairingStatement.{u} := by
  intro ℓ _ X _ M b hb
  exact ⟨FiberPairing.exists_unique ℓ X M b hb, FiberPairing.alternating ℓ X M b hb,
    FiberPairing.transport ℓ X M b⟩

end Langlands.AlgebraicGeometry
