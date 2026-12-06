import Langlands.Algebra.CentralSimple.UnitaryDivisionSplitting
import Langlands.Algebra.DivisionFieldEmbeddingsProof
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The subfield centralizer as an endomorphism algebra -/

noncomputable section

open scoped TensorProduct
open MulOpposite

set_option autoImplicit false

namespace Langlands.CentralDivision

variable {K D L : Type*} [Field K] [DivisionRing D] [Algebra K D]
  [Field L] [Algebra K L] (ι : L →ₐ[K] D)

/-- The centralizer of the embedded subfield. -/
def divisionSubfieldCentralizer : Subalgebra K D :=
  Subalgebra.centralizer K (Set.range ι)

local notation "B" => divisionSubfieldCentralizer ι
local notation "R" => L ⊗[K] D
local notation "V" => Twist K D L ι

theorem mem_divisionSubfieldCentralizer {x : D} :
    x ∈ B ↔ ∀ a : L, ι a * x = x * ι a := by
  rw [divisionSubfieldCentralizer, Subalgebra.mem_centralizer_iff]
  simp

/-- The field embeds in the centre of its centralizer. -/
@[instance_reducible]
def divisionSubfieldCentralizerAlgebra : Algebra L B := by
  let j : L →+* B :=
    { toFun := fun a => ⟨ι a, (mem_divisionSubfieldCentralizer ι).mpr fun c => by
        rw [← map_mul, ← map_mul, mul_comm c a]⟩
      map_zero' := Subtype.ext (map_zero ι)
      map_one' := Subtype.ext (map_one ι)
      map_add' := fun a b => Subtype.ext (map_add ι a b)
      map_mul' := fun a b => Subtype.ext (map_mul ι a b) }
  exact j.toAlgebra' fun a b => Subtype.ext ((mem_divisionSubfieldCentralizer ι).mp b.property a)

private abbrev twistValue (x : V) : D := x

private def centralizerRightMul (b : B) : Module.End R V where
  toFun x := twistValue ι x * b.val
  map_add' x y := add_mul (twistValue ι x) (twistValue ι y) b.val
  map_smul' r x := by
    change (twistRep K D L ι r (twistValue ι x)) * b.val =
      twistRep K D L ι r (twistValue ι x * b.val)
    induction r using TensorProduct.inductionOn with
    | tmul a d =>
      simp only [twistRep_tmul_apply, mul_assoc]
      rw [(mem_divisionSubfieldCentralizer ι).mp b.property a]
    | add r s hr hs =>
      simp only [map_add, LinearMap.add_apply, add_mul, hr, hs]

private theorem end_apply_eq_mul_right (f : Module.End R V) (x : D) :
    twistValue ι (f x) = x * twistValue ι (f (1 : D)) := by
  have h := congrArg (twistValue ι) (f.map_smul ((1 : L) ⊗ₜ[K] x) (1 : D))
  change twistValue ι (f (twistRep K D L ι ((1 : L) ⊗ₜ[K] x) 1)) =
    twistRep K D L ι ((1 : L) ⊗ₜ[K] x) (twistValue ι (f (1 : D))) at h
  simpa only [twistRep_tmul_apply, map_one, mul_one] using h

private theorem end_apply_one_mem_centralizer (f : Module.End R V) :
    (f (1 : D) : D) ∈ B := by
  apply (mem_divisionSubfieldCentralizer ι).mpr
  intro a
  have h := congrArg (twistValue ι) (f.map_smul (a ⊗ₜ[K] (1 : D)) (1 : D))
  change twistValue ι (f (twistRep K D L ι (a ⊗ₜ[K] (1 : D)) 1)) =
    twistRep K D L ι (a ⊗ₜ[K] (1 : D)) (twistValue ι (f (1 : D))) at h
  exact (end_apply_eq_mul_right ι f (ι a)).symm.trans
    (by simpa only [twistRep_tmul_apply, one_mul] using h)

/-- Right multiplication identifies the opposite centralizer with the
endomorphisms of the simple twisted module. -/
def divisionSubfieldCentralizerEnd : Bᵐᵒᵖ ≃+* Module.End R V := by
  let j : Bᵐᵒᵖ →+* Module.End R V :=
    { toFun := fun b => centralizerRightMul ι b.unop
      map_zero' := LinearMap.ext fun (x : D) => mul_zero x
      map_one' := LinearMap.ext fun (x : D) => mul_one x
      map_add' := fun a b => LinearMap.ext fun (x : D) => mul_add x a.unop.val b.unop.val
      map_mul' := fun a b => LinearMap.ext fun (x : D) => (mul_assoc x b.unop.val a.unop.val).symm }
  exact RingEquiv.ofBijective j
    ⟨fun a b hab => MulOpposite.unop_injective (Subtype.ext (by
        have h := DFunLike.congr_fun hab (1 : D)
        change (1 : D) * a.unop.val = 1 * b.unop.val at h
        exact (one_mul _).symm.trans (h.trans (one_mul _)))),
      fun f => ⟨op ⟨f (1 : D), end_apply_one_mem_centralizer ι f⟩,
        LinearMap.ext fun (x : D) => (end_apply_eq_mul_right ι f x).symm⟩⟩

theorem divisionSubfieldCentralizerEnd_apply (b : Bᵐᵒᵖ) (x : D) :
    (divisionSubfieldCentralizerEnd ι b x : D) = x * b.unop.val :=
  rfl

/-- The twisted module is simple since left multiplication by the original
division algebra is transitive on its nonzero vectors. -/
theorem isSimpleModule_twist : IsSimpleModule R V := by
  refine (isSimpleModule_iff_toSpanSingleton_surjective).mpr ⟨inferInstance, ?_⟩
  intro x hx y
  change twistValue ι x ≠ 0 at hx
  refine ⟨(1 : L) ⊗ₜ[K] (twistValue ι y * (twistValue ι x)⁻¹), ?_⟩
  change twistRep K D L ι ((1 : L) ⊗ₜ[K] (twistValue ι y * (twistValue ι x)⁻¹))
    (twistValue ι x) = twistValue ι y
  rw [twistRep_tmul_apply, map_one, mul_one, mul_assoc, inv_mul_cancel₀ hx, mul_one]

section Algebra

private local instance : Algebra L B := divisionSubfieldCentralizerAlgebra ι
local instance : Module L V := Module.compHom V (algebraMap L R)
local instance : IsScalarTower L R V := IsScalarTower.of_compHom L R V

local instance : SMulCommClass R L V where
  smul_comm r a x := by
    change r • (algebraMap L R a • x) = algebraMap L R a • (r • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes a r]

/-- The right-multiplication endomorphism chart respects the subfield scalars. -/
def divisionSubfieldCentralizerEndAlgEquiv : Bᵐᵒᵖ ≃ₐ[L] Module.End R V where
  __ := divisionSubfieldCentralizerEnd ι
  commutes' a := by
    ext x
    change twistValue ι x * ι a = twistRep K D L ι (a ⊗ₜ[K] 1) (twistValue ι x)
    rw [twistRep_tmul_apply, one_mul]

variable [FiniteDimensional K D]

local instance : IsScalarTower K L B :=
  IsScalarTower.of_algebraMap_eq fun a => Subtype.ext (ι.commutes a).symm

theorem finiteDimensional_divisionSubfieldCentralizer : FiniteDimensional L B :=
  Module.Finite.of_restrictScalars_finite K L B

theorem isSimpleRing_divisionSubfieldCentralizer : IsSimpleRing B := by
  let := divisionRingOfFiniteDimensional K B
  infer_instance

/-- For a finite-dimensional central division algebra, the centre of the
subfield centralizer is the subfield itself. -/
theorem isCentral_divisionSubfieldCentralizer [Algebra.IsCentral K D] :
    Algebra.IsCentral L B := by
  classical
  let : IsSimpleRing R := CentralSimple.isSimpleRing_baseChange K D L
  let : Algebra.IsCentral L R := CentralSimple.isCentral_baseChange K D L
  let : IsArtinianRing R := IsArtinianRing.of_finite L R
  let : IsSimpleModule R V := isSimpleModule_twist ι
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R V
  let : IsSimpleModule R I := IsSimpleModule.congr e.symm
  have hiso : IsIsotypicOfType R R V :=
    ((IsSimpleRing.isIsotypic R R) I).of_linearEquiv_type e.symm
  obtain ⟨n, ⟨E⟩⟩ := hiso.linearEquiv_fun
  have hpos : n ≠ 0 := by
    intro hn
    subst n
    exact not_subsingleton R E.toEquiv.subsingleton
  let : NeZero n := ⟨hpos⟩
  let E₁ : Rᵐᵒᵖ ≃ₐ[L] Matrix (Fin n) (Fin n) (Module.End R V) :=
    (AlgEquiv.moduleEndSelf L (A := R)).trans
      ((E.conjAlgEquiv L).trans (endVecAlgEquivMatrixEnd (Fin n) L R V))
  let E₂ : R ≃ₐ[L] Matrix (Fin n) (Fin n) (Module.End R V)ᵐᵒᵖ :=
    (AlgEquiv.opOp L R).trans (E₁.op.trans AlgEquiv.mopMatrix.symm)
  let : Algebra.IsCentral L (Matrix (Fin n) (Fin n) (Module.End R V)ᵐᵒᵖ) :=
    ⟨fun x hx => by
      obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff L).mp
        ((MulEquivClass.apply_mem_center_iff E₂.symm).mpr hx)
      exact ⟨a, by
        change algebraMap L _ a = x
        rw [← E₂.commutes a, ← ha, AlgEquiv.apply_symm_apply]⟩⟩
  let : Algebra.IsCentral L (Module.End R V)ᵐᵒᵖ :=
    Langlands.Algebra.CentralSimple.isCentral_of_matrix (ι := Fin n)
  let E₃ : (Module.End R V)ᵐᵒᵖ ≃ₐ[L] B :=
    (divisionSubfieldCentralizerEndAlgEquiv ι).symm.op.trans (AlgEquiv.opOp L B).symm
  exact Algebra.IsCentral.of_algEquiv L _ _ E₃

end Algebra

end Langlands.CentralDivision
