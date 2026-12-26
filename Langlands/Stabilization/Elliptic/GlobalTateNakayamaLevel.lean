import Langlands.Stabilization.Elliptic.AdelicTorusDuality
import Langlands.Stabilization.Elliptic.AdelicTorusAssembly
import Langlands.Endoscopy.Cover.FiniteWeilMap
import Langlands.Stabilization.Elliptic.GlobalTateNakayamaPairing

/-! # Evaluation of idele classes at cocharacters over a splitting field

For a finite Galois splitting field `E` embedded in `F̄`, evaluating cocharacters of `T`
over `E` at ideles of `E` and passing to `T(Ā)/T(F̄)` kills principal ideles. It
therefore gives an additive map from `C_E ⊗ X_*(T)` to the quotient. The map is
equivariant for the restriction of the absolute Galois group, so it carries one-cocycles
of `Gal(E/F)` to locally constant one-cocycles of the absolute Galois group. -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField groupCohomology
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.Elliptic.GlobalTateNakayama

open Global GroupScheme Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open TensorGaloisPoint TorusTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- A principal idele is the unit `e ⊗ 1` in the tensor description of the adeles. -/
theorem tensorUnit_unitEmbedding (e : Eˣ) :
    tensorUnit F E (IdeleGroup.unitEmbedding (𝓞 E) E e) =
      Units.map (Algebra.TensorProduct.includeLeft (R := F) (S := E) (A := E)
        (B := Adeles F)).toMonoidHom e := by
  apply Units.ext
  change (numberFieldAdeleTensorEquiv F E).symm (algebraMap E (Adeles E) e) = (e : E) ⊗ₜ[F] 1
  apply (numberFieldAdeleTensorEquiv F E).injective
  rw [AlgEquiv.apply_symm_apply, numberFieldAdeleTensorEquiv_tmul, map_one, mul_one]

/-- A cocharacter evaluated at a principal idele is a diagonal point. -/
theorem evaluate_unitEmbedding (x : lattice F T E) (e : Eˣ) :
    evaluate F T E x (IdeleGroup.unitEmbedding (𝓞 E) E e) =
      geometricDiagonal F T.toGrp (Lie.affineMap T.toGrp
        (IsScalarTower.toAlgHom F E (AlgebraicClosure F))
        (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom x) E e)) := by
  have hcomp : (extendTensor F E).comp
      ((Algebra.TensorProduct.includeLeft (R := F) (S := E) (A := E)
        (B := Adeles F)).restrictScalars F) =
      (Algebra.TensorProduct.includeLeft (R := F) (S := F) (A := AlgebraicClosure F)
        (B := Adeles F)).comp (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) := by
    apply AlgHom.ext
    intro a
    rfl
  rw [evaluate_apply, tensorUnit_unitEmbedding,
    WeilGm.cocharacterValue_naturality F E T (CommGroupScheme.groupHom x)
      (Algebra.TensorProduct.includeLeft (R := F) (S := E) (A := E) (B := Adeles F)) e,
    geometricDiagonal, ← Lie.affineMap_comp, ← Lie.affineMap_comp, hcomp]

/-- Principal ideles evaluate trivially in the geometric quotient. -/
theorem adelicEvaluation_unitEmbedding (x : lattice F T E) (e : Eˣ) :
    adelicEvaluation F T E x (IdeleGroup.unitEmbedding (𝓞 E) E e) = 1 := by
  rw [← evaluate_mod, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    evaluate_unitEmbedding]
  exact ⟨_, rfl⟩

/-- Evaluation at an idele class. -/
def classEvaluation (x : lattice F T E) :
    IdeleClassGroup (𝓞 E) E →* TorusAdeleQuotient F T :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (geometricDiagonal F T.toGrp).range).comp
    (evaluate F T E x)) (by
      rintro _ ⟨e, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, evaluate_mod]
      exact adelicEvaluation_unitEmbedding F T E x e)

theorem classEvaluation_mk (x : lattice F T E) (b : Ideles E) :
    classEvaluation F T E x (QuotientGroup.mk b) = adelicEvaluation F T E x b :=
  evaluate_mod F T E x b

/-- The idele-class representation of `Gal(E/F)`. -/
abbrev classRep := relativeIdeleClassRepresentation F E

/-- The cocharacter representation of `Gal(E/F)`. -/
abbrev latRep := TorusPointsTensorGalois.latticeRepresentation F E T

variable (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

/-- Evaluation as a biadditive map on idele classes and cocharacters. -/
def evalPairing : Additive (IdeleClassGroup (𝓞 E) E) →+ lattice F T E →+
    Additive (TorusAdeleQuotient F T) :=
  AddMonoidHom.mk' (fun c => AddMonoidHom.mk'
    (fun x => Additive.ofMul (classEvaluation F T E x c.toMul)) (by
      intro x y
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective c.toMul
      rw [← hb, classEvaluation_mk, classEvaluation_mk, classEvaluation_mk, ← evaluate_mod,
        ← evaluate_mod, ← evaluate_mod, evaluate_add F T E hs, map_mul]
      rfl)) (by
      intro c d
      ext x
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, toMul_add, map_mul]
      rfl)

theorem evalPairing_apply (c : Additive (IdeleClassGroup (𝓞 E) E)) (x : lattice F T E) :
    evalPairing F T E hs c x = Additive.ofMul (classEvaluation F T E x c.toMul) := rfl

/-- The tensor product of idele classes and cocharacters as a representation. -/
abbrev tensorRep : Rep NormalizedTwoCocycle.CoefficientScalars.{0} Gal(E/F) :=
  classRep F E ⊗ latRep F T E

/-- Evaluation on the tensor product of idele classes and cocharacters. -/
def evalTensor : tensorRep F T E →+ Additive (TorusAdeleQuotient F T) :=
  TensorProduct.liftAddHom (evalPairing F T E hs) (by
    intro r c x
    have h1 : r • c = r.down • c := Int.cast_smul_eq_zsmul Tate.IntegralScalar.{0} r.down c
    have h2 : r • x = r.down • x := Int.cast_smul_eq_zsmul Tate.IntegralScalar.{0} r.down x
    rw [h1, h2, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply])

theorem evalTensor_tmul (c : classRep F E) (x : latRep F T E) :
    evalTensor F T E hs (c ⊗ₜ x) = evalPairing F T E hs c x := rfl

theorem evalTensor_tmul_mk (c : classRep F E) (x : latRep F T E) (b : Ideles E)
    (hc : Additive.toMul c = QuotientGroup.mk b) :
    evalTensor F T E hs (c ⊗ₜ x) = Additive.ofMul (adelicEvaluation F T E x b) := by
  rw [evalTensor_tmul, evalPairing_apply]
  exact congrArg Additive.ofMul
    ((congrArg (classEvaluation F T E x) hc).trans (classEvaluation_mk F T E x b))

variable [IsGalois F E]

/-- Restriction from the absolute Galois group. -/
abbrev resE : Gal(AlgebraicClosure F/F) →* Gal(E/F) := AlgEquiv.restrictNormalHom E

theorem classRep_ρ_mk (g : Gal(E/F)) (b : Ideles E) :
    (classRep F E).ρ g (Additive.ofMul (QuotientGroup.mk b : IdeleClassGroup (𝓞 E) E)) =
      Additive.ofMul (QuotientGroup.mk (g • b) : IdeleClassGroup (𝓞 E) E) := rfl

theorem latRep_ρ_apply (g : Gal(E/F)) (x : lattice F T E) :
    (latRep F T E).ρ g x = cocharacterLattice.galoisRepresentation F E T g x := rfl

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E] in
theorem smul_mk' (σ : Gal(AlgebraicClosure F/F)) (p : OverAdeles F T.toGrp) :
    σ • (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range p : TorusAdeleQuotient F T) =
      QuotientGroup.mk' (geometricDiagonal F T.toGrp).range
        (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ p) := rfl

theorem classRep_ρ_toMul (g : Gal(E/F)) (c : classRep F E) (b : Ideles E)
    (hc : Additive.toMul c = QuotientGroup.mk b) :
    Additive.toMul ((classRep F E).ρ g c) = QuotientGroup.mk (g • b) := by
  have hc' : c = Additive.ofMul (QuotientGroup.mk b : IdeleClassGroup (𝓞 E) E) := by
    rw [← hc]; rfl
  subst hc'
  rfl

theorem tensorRep_ρ_tmul (g : Gal(E/F)) (c : classRep F E) (x : latRep F T E) :
    (tensorRep F T E).ρ g (c ⊗ₜ x) = (classRep F E).ρ g c ⊗ₜ (latRep F T E).ρ g x :=
  tensor_ρ_tmul (classRep F E) (latRep F T E) g c x

theorem resE_apply (σ : Gal(AlgebraicClosure F/F)) : resE F E σ = σ.restrictNormal E := rfl

/-- Evaluation at an idele intertwines the restricted action with the action on the
quotient. -/
theorem adelicEvaluation_equivariant (σ : Gal(AlgebraicClosure F/F)) (x : lattice F T E)
    (b : Ideles E) :
    adelicEvaluation F T E (cocharacterLattice.galoisRepresentation F E T (σ.restrictNormal E) x)
      (σ.restrictNormal E • b) = σ • adelicEvaluation F T E x b := by
  rw [← evaluate_mod, ← evaluate_mod, smul_mk']
  exact (congrArg (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range)
    (evaluate_conjugate F T E σ x b)).symm

theorem evalTensor_equivariant_tmul (σ : Gal(AlgebraicClosure F/F)) (c : classRep F E)
    (x : latRep F T E) :
    evalTensor F T E hs ((tensorRep F T E).ρ (resE F E σ) (c ⊗ₜ x)) =
      Additive.ofMul (σ • (evalTensor F T E hs (c ⊗ₜ x)).toMul) := by
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  rw [tensorRep_ρ_tmul, evalTensor_tmul_mk F T E hs _ _ _ hb.symm,
    evalTensor_tmul_mk F T E hs _ _ _ (classRep_ρ_toMul F E _ c b hb.symm), toMul_ofMul,
    latRep_ρ_apply, resE_apply]
  exact congrArg Additive.ofMul (adelicEvaluation_equivariant F T E σ x b)

/-- Evaluation intertwines the restricted action with the action on the quotient. -/
theorem evalTensor_equivariant (σ : Gal(AlgebraicClosure F/F))
    (t : tensorRep F T E) :
    evalTensor F T E hs ((tensorRep F T E).ρ (resE F E σ) t) =
      Additive.ofMul (σ • (evalTensor F T E hs t).toMul) := by
  induction t using TensorProduct.inductionOn with
  | tmul c x => exact evalTensor_equivariant_tmul F T E hs σ c x
  | add s t hs' ht' =>
    rw [map_add, map_add, hs', ht', map_add, toMul_add, smul_mul', ofMul_mul]

/-- Restriction to `E` is locally constant on the absolute Galois group. -/
theorem resE_isLocallyConstant : IsLocallyConstant (resE F E) :=
  (IsLocallyConstant.of_discrete (fun g : Gal(E/F) => g)).comp_continuous
    (Langlands.Endoscopy.Cover.continuous_restrictNormalHom_of_finiteDimensional F E
      (AlgebraicClosure F))

variable [Fintype Gal(E/F)]

/-- A one-cocycle of `Gal(E/F)` with values in `C_E ⊗ X_*(T)` gives a cocycle of the
absolute Galois group with values in `T(Ā)/T(F̄)`. -/
def levelCocycle (z : cocycles₁ (classRep F E ⊗ latRep F T E)) :
    TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T) :=
  ⟨fun σ => (evalTensor F T E hs (z (resE F E σ))).toMul, fun σ τ => by
    show (evalTensor F T E hs (z (resE F E (σ * τ)))).toMul =
      (evalTensor F T E hs (z (resE F E σ))).toMul *
        σ • (evalTensor F T E hs (z (resE F E τ))).toMul
    rw [map_mul, (mem_cocycles₁_iff (A := classRep F E ⊗ latRep F T E) z).mp z.property,
      map_add, toMul_add, evalTensor_equivariant, toMul_ofMul, mul_comm]⟩

theorem levelCocycle_apply (z : cocycles₁ (classRep F E ⊗ latRep F T E))
    (σ : Gal(AlgebraicClosure F/F)) :
    (levelCocycle F T E hs z).val σ = (evalTensor F T E hs (z (resE F E σ))).toMul := rfl

theorem levelCocycle_isLocallyConstant (z : cocycles₁ (classRep F E ⊗ latRep F T E)) :
    IsLocallyConstant (levelCocycle F T E hs z).val :=
  (resE_isLocallyConstant F E).comp (fun g => (evalTensor F T E hs (z g)).toMul)

/-- The class of the evaluated cocycle. -/
def levelClass (z : cocycles₁ (classRep F E ⊗ latRep F T E)) : TorusAdeleH1 F T :=
  lcClass (levelCocycle F T E hs z) (levelCocycle_isLocallyConstant F T E hs z)

/-- Cohomologous cocycles have the same evaluated class. -/
theorem levelClass_eq_of_H1π_eq (z z' : cocycles₁ (classRep F E ⊗ latRep F T E))
    (h : H1π _ z = H1π _ z') : levelClass F T E hs z = levelClass F T E hs z' := by
  obtain ⟨w, hw⟩ := (H1π_eq_iff z z').mp h
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨((evalTensor F T E hs w).toMul)⁻¹, fun σ => ?_⟩
  have hσ : (classRep F E ⊗ latRep F T E).ρ (resE F E σ) w - w = z (resE F E σ) - z' (resE F E σ) :=
    congrFun hw (resE F E σ)
  rw [levelCocycle_apply, levelCocycle_apply]
  have h2 : z' (resE F E σ) = z (resE F E σ) - ((classRep F E ⊗ latRep F T E).ρ (resE F E σ) w - w) := by
    rw [hσ]; abel
  rw [h2, map_sub (evalTensor F T E hs), map_sub (evalTensor F T E hs),
    evalTensor_equivariant, toMul_sub, toMul_sub, toMul_ofMul, smul_inv']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

/-- Evaluation of classes of cocycles is multiplicative. -/
theorem levelClass_add (z z' : cocycles₁ (classRep F E ⊗ latRep F T E)) :
    levelClass F T E hs (z + z') = levelClass F T E hs z * levelClass F T E hs z' := by
  apply Subtype.ext
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  change (evalTensor F T E hs ((z + z') (resE F E σ))).toMul =
    (evalTensor F T E hs (z (resE F E σ))).toMul * (evalTensor F T E hs (z' (resE F E σ))).toMul
  rw [show (z + z') (resE F E σ) = z (resE F E σ) + z' (resE F E σ) from rfl, map_add, toMul_add]

end Langlands.Stabilization.Elliptic.GlobalTateNakayama
