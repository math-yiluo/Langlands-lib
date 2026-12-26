import Langlands.Stabilization.Elliptic.GlobalTateNakayamaFixed
import Langlands.Stabilization.Elliptic.TorusHasseConnecting

/-! # Galois-fixed classes of `T(Ā)/T(F̄)` as invariant idèle-class tensors -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.Elliptic.TorusShaBridge

open Global GroupScheme ClassFieldTheory.Global GlobalTateNakayama TorusHasseConnecting TorusTransfer
open GroupScheme.NumberFieldHasseKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

variable {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

theorem evalTensor_fixed (t : (tensorRep F T E).ρ.invariants) (σ : Gal(AlgebraicClosure F/F)) :
    σ • Additive.toMul (evalTensor F T E hs t.1) = Additive.toMul (evalTensor F T E hs t.1) := by
  have h := evalTensor_equivariant F T E hs σ t.1
  rw [t.2 (resE F E σ)] at h
  exact (congrArg Additive.toMul h).symm

/-- Evaluation of invariant idèle-class tensors, as Galois-fixed classes of `T(Ā)/T(F̄)`. -/
def evalFixed : (tensorRep F T E).ρ.invariants →+ Additive (FixedClasses T) where
  toFun t := Additive.ofMul ⟨Additive.toMul (evalTensor F T E hs t.1), evalTensor_fixed T E hs t⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change Additive.toMul (evalTensor F T E hs 0) = 1
    rw [map_zero]
    rfl
  map_add' t t' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change Additive.toMul (evalTensor F T E hs (t.1 + t'.1)) =
      Additive.toMul (evalTensor F T E hs t.1) * Additive.toMul (evalTensor F T E hs t'.1)
    rw [map_add, toMul_add]

theorem evalFixed_apply (t : (tensorRep F T E).ρ.invariants) :
    ((Additive.toMul (evalFixed T E hs t) : FixedClasses T) : TorusAdeleQuotient F T) =
      Additive.toMul (evalTensor F T E hs t.1) :=
  rfl

variable [IsAffine T.toGrp.X.left]

theorem evalFixed_injective : Function.Injective (evalFixed T E hs) := by
  intro t t' h
  apply Subtype.ext
  apply evalTensor_injective F T E hs
  have h' := congrArg (fun b => ((Additive.toMul b : FixedClasses T) : TorusAdeleQuotient F T)) h
  exact Additive.toMul.injective h'

theorem evalFixed_surjective (hT : IsTorus T.toGrp) : Function.Surjective (evalFixed T E hs) := by
  intro b
  obtain ⟨t, ht⟩ := exists_evalTensor_eq F T E hs hT (Additive.toMul b).1
    (fun σ _ => (Additive.toMul b).2 σ)
  have hinv : ∀ g : Gal(E/F), (tensorRep F T E).ρ g t = t := by
    intro g
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E)
      (E := AlgebraicClosure F) g
    apply evalTensor_injective F T E hs
    have h := evalTensor_equivariant F T E hs σ t
    change evalTensor F T E hs ((tensorRep F T E).ρ (resE F E σ) t) = _
    rw [h, ht, toMul_ofMul, (Additive.toMul b).2 σ]
  refine ⟨⟨t, hinv⟩, ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  change Additive.toMul (evalTensor F T E hs t) = _
  rw [ht, toMul_ofMul]

section Coordinates

/-- The tensor description of the idèles as a linear equivalence of additive groups. -/
def tuLin : Additive (Ideles E) ≃ₗ[ULift.{0} ℤ] Additive (E ⊗[F] Adeles F)ˣ :=
  (MulEquiv.toAdditive (Units.mapEquiv
    (numberFieldAdeleTensorEquiv F E).symm.toRingEquiv.toMulEquiv)).toIntLinearEquiv.restrictScalars
      (ULift.{0} ℤ)

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [IsGalois F E] in
theorem tuLin_apply (j : Additive (Ideles E)) :
    tuLin E j = Additive.ofMul (TorusTransfer.tensorUnit F E (Additive.toMul j)) :=
  rfl

/-- Idèles tensor cocharacters as points of `T` over `E ⊗ A_F`. -/
def coordEquiv :
    TensorProduct (ULift.{0} ℤ) (Additive (Ideles E)) (lattice F T E) ≃ₗ[ULift.{0} ℤ]
      Additive (AdelicLocalization.AP F E T) :=
  (TensorProduct.congr (tuLin E) (LinearEquiv.refl _ _)).trans
    (AdelicLocalization.evalEquiv F E T (E ⊗[F] Adeles F) hs)

omit [IsAffine T.toGrp.X.left] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E] in
theorem quot_tensor_eq (s : (relativeIdeleRepresentation F E ⊗ latRep F T E : Rep _ _)) :
    (ideleQuotientCoefficients F E ⊗ₘ 𝟙 (latRep F T E)).hom s =
      coordClass F T E (TensorProduct.map (tuLin E).toLinearMap LinearMap.id s) := by
  induction s using TensorProduct.inductionOn with
  | tmul j x =>
    change TensorProduct.tmul _ ((ideleQuotientCoefficients F E).hom j) x =
      coordClass F T E (TensorProduct.tmul _ (tuLin E j) x)
    rw [tuLin_apply, coordClass_tmul]
    congr 1
    apply Additive.toMul.injective
    rw [unitClass_apply, untensorUnit_tensorUnit, ideleQuotientCoefficients_apply]
    rfl
  | add s t hs' ht' => rw [map_add, map_add, map_add, hs', ht']

omit [IsAffine T.toGrp.X.left] [IsGalois F E] in
theorem evalTensor_quot (s : (relativeIdeleRepresentation F E ⊗ latRep F T E : Rep _ _)) :
    evalTensor F T E hs ((ideleQuotientCoefficients F E ⊗ₘ 𝟙 (latRep F T E)).hom s) =
      Additive.ofMul (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range
        (AdelicLocalization.up F E T (Additive.toMul (coordEquiv T E hs s)))) := by
  rw [quot_tensor_eq, evalTensor_coordClass]
  rfl

omit [IsAffine T.toGrp.X.left] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E] in
theorem tuLin_tensor_smul (g : Gal(E/F))
    (s : (relativeIdeleRepresentation F E ⊗ latRep F T E : Rep _ _)) :
    TensorProduct.map (AdelicLocalization.unitLinear
        (TensorGaloisPoint.coefficientConjugate F E (Adeles F) g).toRingHom)
      (AdelicLocalization.action F E T g)
      (TensorProduct.map (tuLin E).toLinearMap LinearMap.id s) =
    TensorProduct.map (tuLin E).toLinearMap LinearMap.id
      ((relativeIdeleRepresentation F E ⊗ latRep F T E : Rep _ _).ρ g s) := by
  induction s using TensorProduct.inductionOn with
  | tmul j x =>
    change TensorProduct.tmul _ (AdelicLocalization.unitLinear
        (TensorGaloisPoint.coefficientConjugate F E (Adeles F) g).toRingHom
          (tuLin E j)) (AdelicLocalization.action F E T g x) =
      TensorProduct.tmul _ (tuLin E ((relativeIdeleRepresentation F E).ρ g j))
        ((latRep F T E).ρ g x)
    rw [relativeIdeleRepresentation_apply, tuLin_apply, tuLin_apply, toMul_ofMul]
    congr 1
    change Additive.ofMul (Units.map _ (TorusTransfer.tensorUnit F E
        (Additive.toMul (j : Additive (Ideles E))))) =
      Additive.ofMul (TorusTransfer.tensorUnit F E (g • (Additive.toMul (j : Additive (Ideles E)) :
        Ideles E)))
    rw [TorusTransfer.tensorUnit_smul]
  | add s t hs' ht' => rw [map_add, map_add, map_add, map_add, hs', ht']

omit [IsAffine T.toGrp.X.left] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E] in
theorem conj_coordEquiv (g : Gal(E/F))
    (s : (relativeIdeleRepresentation F E ⊗ latRep F T E : Rep _ _)) :
    AdelicLocalization.conj F E T g (Additive.toMul (coordEquiv T E hs s)) =
      Additive.toMul (coordEquiv T E hs
        ((relativeIdeleRepresentation F E ⊗ latRep F T E : Rep _ _).ρ g s)) := by
  have hf : ∀ x : E, TensorGaloisPoint.coefficientConjugate F E (Adeles F) g
      (algebraMap E (E ⊗[F] Adeles F) x) = algebraMap E (E ⊗[F] Adeles F) (g x) := by
    intro x
    exact TensorGaloisPoint.coefficientConjugate_tmul F E (Adeles F) g x 1
  have key : coordEquiv T E hs ((relativeIdeleRepresentation F E ⊗ latRep F T E : Rep _ _).ρ g s) =
      Additive.ofMul (Lie.affineMap T.toGrp (TensorGaloisPoint.coefficientConjugate F E (Adeles F) g)
        (Additive.toMul (coordEquiv T E hs s))) := by
    have h := AdelicLocalization.eval_map F E T hs g
      (TensorGaloisPoint.coefficientConjugate F E (Adeles F) g) hf
      (TensorProduct.map (tuLin E).toLinearMap LinearMap.id s)
    rw [tuLin_tensor_smul] at h
    exact h
  rw [key, toMul_ofMul]
  rfl

/-- **Rational classes.** A Galois-fixed class of `T(Ā)/T(F̄)` comes from a Galois-fixed adelic
point exactly when the corresponding invariant idèle-class tensor comes from an invariant idèle
tensor. -/
theorem rational_iff (t : (tensorRep F T E).ρ.invariants) :
    (∃ s : OverAdeles F T.toGrp, (∀ σ, TorusHasseConnecting.conj T σ s = s) ∧
      (QuotientGroup.mk s : TorusAdeleQuotient F T) =
        ((Additive.toMul (evalFixed T E hs t) : FixedClasses T) : TorusAdeleQuotient F T)) ↔
    t ∈ LinearMap.range ((Rep.invariantsFunctor _ _).map
      (ideleQuotientCoefficients F E ⊗ₘ 𝟙 (latRep F T E))).hom := by
  constructor
  · rintro ⟨s, hfix, hmk⟩
    obtain ⟨y, rfl⟩ := AdelicLocalization.fixed_point F E T s fun σ => hfix _
    have hy : ∀ g : Gal(E/F), AdelicLocalization.conj F E T g y = y := by
      intro g
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E)
        (E := AlgebraicClosure F) g
      apply AdelicLocalization.up_injective F E T
      rw [← AdelicLocalization.conj_up]
      exact hfix σ
    let j := (coordEquiv T E hs).symm (Additive.ofMul y)
    have hj : ∀ g : Gal(E/F),
        (relativeIdeleRepresentation F E ⊗ latRep F T E : Rep _ _).ρ g j = j := by
      intro g
      apply (coordEquiv T E hs).injective
      apply Additive.toMul.injective
      rw [← conj_coordEquiv]
      simp only [j, LinearEquiv.apply_symm_apply, toMul_ofMul]
      exact hy g
    refine ⟨⟨j, hj⟩, Subtype.ext ?_⟩
    change (ideleQuotientCoefficients F E ⊗ₘ 𝟙 (latRep F T E)).hom j = t.1
    apply evalTensor_injective F T E hs
    rw [evalTensor_quot]
    simp only [j, LinearEquiv.apply_symm_apply, toMul_ofMul]
    rw [evalFixed_apply] at hmk
    rw [QuotientGroup.mk'_apply, hmk, ofMul_toMul]
  · rintro ⟨j, hj⟩
    refine ⟨AdelicLocalization.up F E T (Additive.toMul (coordEquiv T E hs j.1)), fun σ => ?_, ?_⟩
    · change AdelicLocalization.conj F (AlgebraicClosure F) T σ _ = _
      rw [AdelicLocalization.conj_up, conj_coordEquiv, j.2]
    · rw [evalFixed_apply, ← hj]
      change _ = Additive.toMul (evalTensor F T E hs
        ((ideleQuotientCoefficients F E ⊗ₘ 𝟙 (latRep F T E)).hom j.1))
      rw [evalTensor_quot, toMul_ofMul]
      rfl

end Coordinates

section Kernel

variable [LocallyOfFiniteType T.toGrp.X.hom]

/-- Invariant idèle-class tensors to first Galois cohomology: evaluation followed by the
connecting map. -/
def toH1 : (tensorRep F T E).ρ.invariants →+
    Additive (Endoscopy.TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp)) :=
  (connecting T).toAdditive.comp (evalFixed T E hs)

omit [LocallyOfFiniteType T.toGrp.X.hom] in
theorem toH1_apply (t : (tensorRep F T E).ρ.invariants) :
    Additive.toMul (toH1 T E hs t) = connecting T (Additive.toMul (evalFixed T E hs t)) :=
  rfl

omit [LocallyOfFiniteType T.toGrp.X.hom] in
theorem ker_toH1 :
    (toH1 T E hs).ker = (LinearMap.range ((Rep.invariantsFunctor _ _).map
      (ideleQuotientCoefficients F E ⊗ₘ 𝟙 (latRep F T E))).hom).toAddSubgroup := by
  ext t
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← rational_iff T E hs]
  rw [← connecting_eq_one_iff]
  constructor
  · intro h
    exact congrArg Additive.toMul h
  · intro h
    exact congrArg Additive.ofMul h

theorem mem_range_toH1 (hT : IsTorus T.toGrp)
    (c : Endoscopy.TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp)) :
    Additive.ofMul c ∈ (toH1 T E hs).range ↔ c ∈ GaloisKernel T.toGrp := by
  constructor
  · rintro ⟨t, ht⟩
    have h := connecting_mem_galoisKernel T (Additive.toMul (evalFixed T E hs t))
    rw [← toH1_apply, ht, toMul_ofMul] at h
    exact h
  · intro hc
    obtain ⟨b, hb⟩ := exists_connecting_eq T hT c hc
    obtain ⟨t, ht⟩ := evalFixed_surjective T E hs hT (Additive.ofMul b)
    refine ⟨t, ?_⟩
    apply Additive.toMul.injective
    rw [toH1_apply, ht, toMul_ofMul, hb, toMul_ofMul]

/-- **The Galois localization kernel** of a torus split by `E` is the cokernel of the invariant
idèle tensors in the invariant idèle-class tensors. -/
def galoisKernelEquiv (hT : IsTorus T.toGrp) :
    ((tensorRep F T E).ρ.invariants ⧸ LinearMap.range ((Rep.invariantsFunctor _ _).map
      (ideleQuotientCoefficients F E ⊗ₘ 𝟙 (latRep F T E))).hom) ≃
      GaloisKernel T.toGrp :=
  ((QuotientAddGroup.quotientAddEquivOfEq (ker_toH1 T E hs)).symm.trans
    (QuotientAddGroup.quotientKerEquivRange (toH1 T E hs))).toEquiv.trans
    { toFun := fun x => ⟨Additive.toMul x.1, (mem_range_toH1 T E hs hT _).mp x.2⟩
      invFun := fun c => ⟨Additive.ofMul c.1, (mem_range_toH1 T E hs hT _).mpr c.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Kernel

end Langlands.Stabilization.Elliptic.TorusShaBridge
