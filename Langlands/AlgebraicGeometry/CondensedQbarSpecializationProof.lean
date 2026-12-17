import Langlands.AlgebraicGeometry.CondensedQbarSpecialization
import Langlands.AlgebraicGeometry.ProEtaleGeometricSpecializationProof
import Langlands.AlgebraicGeometry.ProEtaleGeometricEvaluationProof
import Langlands.AlgebraicGeometry.CondensedQbarFiberScalarsProof

/-! # Linear specialization by transport of pro-étale germs -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

namespace FiberSpecialization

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

private theorem represent (x : X) (M : Modules ℓ X) (z : (fiber ℓ X x).obj M) :
    ∃ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U) (m : M.X.obj.obj (op U)),
      condensedQbarGerm ℓ X x M U a m = z := by
  obtain ⟨e, he⟩ := compare ℓ X x
  obtain ⟨U, a, m, hm⟩ := (residueProEtalePoint X x).toPresheafFiber_jointly_surjective
    (P := M.X.obj) (e.inv.app M z)
  refine ⟨U, a, m, ?_⟩
  rw [← he]
  exact (congrArg (fun q => e.hom.app M q) hm).trans
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (e.inv_hom_id_app M)) z)

private theorem germ_map (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
    (M : Modules ℓ X) (U : X.ProEt) (a : (residueProEtalePoint X t).fiber.obj U) :
    (residueProEtalePoint X t).toPresheafFiber U a M.X.obj ≫ f.sheafFiber.app M.X =
      (residueProEtalePoint X s).toPresheafFiber U (f.hom.app U a) M.X.obj := by
  change (residueProEtalePoint X t).toPresheafFiber U a M.X.obj ≫
    f.presheafFiber.app M.X.obj = _
  simp

private theorem transport [TopologicalSpace.NoetherianSpace X]
    (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t) :
    ∃! α : fiber ℓ X t ⟶ fiber ℓ X s, TransportsGeometricGerms ℓ X s t f α := by
  obtain ⟨es, hs⟩ := compare ℓ X s
  obtain ⟨et, ht⟩ := compare ℓ X t
  let δ : additiveFiber ℓ X t ⟶ additiveFiber ℓ X s :=
    et.inv ≫ Functor.whiskerLeft (Mod.forget (coeff ℓ X)) f.sheafFiber ≫ es.hom
  obtain ⟨α, hα, _⟩ := (condensedQbarFiberScalars ℓ X).2 t s δ
  have ha : TransportsGeometricGerms ℓ X s t f α := by
    intro M U a
    have h := NatTrans.congr_app hα M
    simp only [Functor.whiskerRight_app, δ, NatTrans.comp_app, Functor.whiskerLeft_app] at h
    rw [h, ← ht, ← hs]
    erw [Category.assoc, Iso.hom_inv_id_app_assoc, ← Category.assoc, germ_map]
    rfl
  refine ⟨α, ha, ?_⟩
  intro β hβ
  apply NatTrans.ext
  funext M
  apply ModuleCat.hom_ext
  ext z
  obtain ⟨U, a, m, hm⟩ := represent ℓ X t M z
  rw [← hm]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    ((hβ M U a).trans (ha M U a).symm)) m

end FiberSpecialization

theorem condensedQbarSpecialization : CondensedQbarSpecializationStatement.{u} := by
  intro ℓ _ X _
  refine ⟨FiberSpecialization.represent ℓ X, FiberSpecialization.transport ℓ X, ?_⟩
  intro s t h
  obtain ⟨f, _⟩ := proEtaleGeometricSpecialization X s t h
  exact ⟨f, (FiberSpecialization.transport ℓ X s t f).exists⟩

end Langlands.AlgebraicGeometry
