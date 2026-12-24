import Langlands.Ngo.Nonstandard.GenericStalk
import Langlands.Correspondence.Laumon.GenericPathHomSurjective
import Langlands.Correspondence.Laumon.FieldMonodromyBaseChange
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.FrobeniusRestriction

/-! # Galois coverage at the geometric generic point of a support -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u w
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.FiniteEtale
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Henniart.Laumon

variable {Y : Scheme.{u}}

section Closure
variable {K : Type u} [Field K] (f : Spec (.of K) ⟶ Y)

private lemma closure_comp {Ω : Type u} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (e : AlgebraicClosure Ω ≃ₐ[K] AlgebraicClosure K) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ fieldGeometricPoint K Ω ≫ f =
      pointOfAlgebra (AlgebraicClosure K) f := by
  rw [fieldGeometricPoint_eq_specAlgebraMap, Scheme.specAlgebraMap, ← Category.assoc,
    ← Spec.map_comp, pointOfAlgebra]
  congr 2
  ext a
  exact e.commutes a

private lemma conjugate_comp {L : Type u} [Field L] [Algebra K L]
    (e : L ≃ₐ[K] AlgebraicClosure K) (s : L ≃ₐ[K] L) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom (s : L →+* L)) =
      Spec.map (CommRingCat.ofHom ((e.symm.trans (s.trans e)) :
        AlgebraicClosure K →+* AlgebraicClosure K)) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  change e (s x) = e (s (e.symm (e x)))
  rw [e.symm_apply_apply]

/-- A connected-cover criterion with the fibre taken over the algebraic
closure of the original field, including the imperfect case. -/
theorem galoisToAut_surjective [ConnectedSpace Y]
    (hf : ∀ P : Y.FiniteEtale, PreGaloisCategory.IsConnected P →
      PreGaloisCategory.IsConnected ((Scheme.FiniteEtale.pullback f).obj P)) :
    Function.Surjective (galoisToAut (Ω := AlgebraicClosure K) f) := by
  let Ω := SeparableClosure K
  let e : AlgebraicClosure Ω ≃ₐ[K] AlgebraicClosure K :=
    IsAlgClosure.equivOfAlgebraic K Ω _ _
  let i := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  let τ := fiberIsoOfIso i (closure_comp f e)
  intro g
  obtain ⟨a, ha⟩ := pullbackPathHom_surjective f (fieldGeometricPoint K Ω) hf
    ((Iso.conjAut τ).symm g)
  obtain ⟨σ, rfl⟩ := (fieldGaloisToAut_isHomeomorph K Ω).surjective a
  let s := fieldGaloisLift K Ω σ
  refine ⟨e.symm.trans (s.trans e), ?_⟩
  rw [← (Iso.conjAut τ).apply_symm_apply g, ← ha]
  ext P x
  obtain ⟨y, rfl⟩ : ∃ y, τ.hom.app P y = x :=
    ⟨τ.inv.app P x, ConcreteCategory.congr_hom (τ.inv_hom_id_app P) x⟩
  apply fiber_ext
  change ((galoisToAut f _).asIso.hom.app P (τ.hom.app P y)).left =
    (τ.hom.app P ((pullbackPathIso f (galoisToAut (𝟙 _) s).asIso).hom.app P
      (τ.inv.app P (τ.hom.app P y)))).left
  rw [show τ.inv.app P (τ.hom.app P y) = y from
    ConcreteCategory.congr_hom (τ.hom_inv_id_app P) y]
  change Spec.map (CommRingCat.ofHom (e.symm.trans (s.trans e)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ y.left =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom s.toRingHom) ≫
        Limits.pullback.lift y.left (fieldGeometricPoint K Ω) (fiber_left_comp _ y)) ≫
      Limits.pullback.fst P.obj.hom f
  conv_rhs =>
    arg 2
    equals Spec.map (CommRingCat.ofHom s.toRingHom) ≫ y.left =>
      exact (Category.assoc _ _ _).trans (congrArg (Spec.map (CommRingCat.ofHom s.toRingHom) ≫ ·)
        (Limits.pullback.lift_fst _ _ _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ y.left) (conjugate_comp e s).symm).trans (Category.assoc _ _ _))

private abbrev closurePath := galoisToAut (Ω := AlgebraicClosure K) f

end Closure

/-- The Galois action on the fibre functor at the point used for perverse stalks. -/
def genericGaloisPath (b : Y) :
    (AlgebraicClosure (Y.residueField b) ≃ₐ[Y.residueField b] AlgebraicClosure (Y.residueField b)) →*
      Aut (fiber (CondensedQbarGeometricEvaluation.geometricPoint Y b)) :=
  closurePath (K := Y.residueField b) (Y.fromSpecResidueField b)

/-- All loops are realized by Galois elements at a regular generic point. -/
theorem genericGaloisPath_surjective [IsLocallyNoetherian Y] [IrreducibleSpace Y] [IsRegular Y]
    (b : Y) (hb : IsGenericPoint b Set.univ) : Function.Surjective (genericGaloisPath b) := by
  refine galoisToAut_surjective (K := Y.residueField b) (Y.fromSpecResidueField b) ?_
  intro P hP
  apply isConnected_pullback_of_genericPoint_mem_range
    (fun y => ⟨inferInstance, IsRegular.isIntegrallyClosed_stalk y⟩)
  exact ⟨default, (Y.fromSpecResidueField_apply b _).trans (hb.eq (genericPoint_spec Y))⟩

end Langlands.Ngo.Nonstandard
