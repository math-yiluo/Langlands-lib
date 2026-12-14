import Langlands.Algebra.LocalDivisionUnramifiedSubfield
import Langlands.Algebra.ReducedCharpolyRegularPowers
import Langlands.Algebra.ReducedNormSubfield
import Langlands.Shimura.PEL.HarrisFormNorms
import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalizationField
import Langlands.ClassFieldTheory.Global.QuadraticTensorUnitConjugation

/-! # Transfer of the quadratic norm test to the auxiliary imaginary field -/

noncomputable section

open NumberField Langlands.GroupScheme.SU3Root
open Langlands.ClassFieldTheory.Global.TensorUnitShapiro
open Langlands.Algebra (tensorNorm tensorNorm_naturality)
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualChange

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  (L : Type) [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L K]

omit [NumberField E] in
private theorem conjugate_aux (l : L) :
    cmConjugation E K (algebraMap L K l) = algebraMap L K (conjugation ℚ L l) := by
  let φ : K →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  rw [embedding_cmConjugation, ← conjugation_unique ℚ L _ (cmConjugation_ne_one ℚ L)]
  exact (embedding_cmConjugation ℚ L (φ.comp (algebraMap L K)) l).symm

/-- The CM centre is the tensor product of its real field and the auxiliary
imaginary quadratic field. -/
def centerProduct : E ⊗[ℚ] L ≃ₐ[ℚ] K := by
  let f : E ⊗[ℚ] L →ₐ[E] K := Algebra.TensorProduct.productLeftAlgHom
    (Algebra.ofId E K) (IsScalarTower.toAlgHom ℚ L K)
  have hs : Function.Surjective f := by
    rw [← AlgHom.range_eq_top]
    let := Subalgebra.isSimpleOrder_of_finrank (Algebra.IsQuadraticExtension.finrank_eq_two E K)
    refine (eq_bot_or_eq_top f.range).resolve_left ?_
    intro hb
    apply cmConjugation_ne_one ℚ L
    ext l
    have hl : algebraMap L K l ∈ f.range := ⟨1 ⊗ₜ[ℚ] l, by
      change algebraMap E K 1 * algebraMap L K l = _
      rw [map_one, one_mul]⟩
    rw [hb, Algebra.mem_bot] at hl
    obtain ⟨e, he⟩ := hl
    apply (algebraMap L K).injective
    change algebraMap L K (cmConjugation ℚ L l) = algebraMap L K l
    rw [conjugation_unique ℚ L _ (cmConjugation_ne_one ℚ L), ← conjugate_aux (E := E) L,
      ← he, AlgEquiv.commutes]
  have he : Module.finrank E (E ⊗[ℚ] L) = Module.finrank E K := by
    rw [Module.finrank_baseChange, Algebra.IsQuadraticExtension.finrank_eq_two,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  exact (AlgEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    he (f := f.toLinearMap)).mpr hs, hs⟩).restrictScalars ℚ

variable (R : Type) [Field R] [Algebra ℚ R]

local notation "SL" => (L ⊗[ℚ] R)
local notation "σ" => (cmConjugation E K).restrictScalars ℚ
local notation "τ" => quadraticTensorConjugation (B := L) (S := R) (F := ℚ)
local notation "c" => Algebra.TensorProduct.map (σ).toAlgHom (AlgHom.id ℚ R)

private def regroup : E ⊗[ℚ] SL ≃ₐ[ℚ] K ⊗[ℚ] R :=
  (Algebra.TensorProduct.assoc ℚ ℚ ℚ E L R).symm.trans
    (Algebra.TensorProduct.congr (centerProduct L) (AlgEquiv.refl : R ≃ₐ[ℚ] R))

private theorem regroup_conj (y : E ⊗[ℚ] SL) :
    regroup (E := E) (K := K) L R (Algebra.TensorProduct.lTensor (S := E) E (τ).toAlgHom y) =
      c (regroup L R y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul e x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul l r =>
      change (algebraMap E K e * algebraMap L K (conjugation ℚ L l)) ⊗ₜ[ℚ] r =
        cmConjugation E K (algebraMap E K e * algebraMap L K l) ⊗ₜ[ℚ] r
      rw [map_mul, AlgEquiv.commutes, conjugate_aux L]

omit [IsTotallyReal E] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] in
private theorem norm_scalar (e : E) :
    tensorNorm ℚ E SL (e ⊗ₜ[ℚ] (1 : SL)) = algebraMap ℚ SL (Algebra.norm ℚ e) := by
  let f := Algebra.ofId ℚ SL
  have h := tensorNorm_naturality f (e ⊗ₜ[ℚ] (1 : ℚ))
  rw [Langlands.Algebra.tensorNorm_tmul, ValuationTheory.Completion.algebra_norm_baseChange_tmul] at h
  change tensorNorm ℚ E SL (e ⊗ₜ[ℚ] f 1) = f (algebraMap ℚ ℚ (Algebra.norm ℚ e)) at h
  rw [map_one, Algebra.algebraMap_self_apply] at h
  exact h

/-- Transfer a norm equation in the centre to a quadratic norm equation over
rational scalars, allowing the auxiliary field to split after base change. -/
theorem exists_norm_of_center (e : E) (x : (K ⊗[ℚ] R)ˣ)
    (hx : algebraMap E K e ⊗ₜ[ℚ] (1 : R) = x.val * c x.val) :
    ∃ z : (R ⊗[ℚ] L)ˣ, algebraMap ℚ R (Algebra.norm ℚ e) = Algebra.norm R z.val := by
  let u := regroup (K := K) (E := E) L R
  let y := Units.map u.symm.toMonoidHom x
  have hy : u y.val = x.val := u.apply_symm_apply _
  have he : e ⊗ₜ[ℚ] (1 : SL) = y.val * Algebra.TensorProduct.lTensor (S := E) E (τ).toAlgHom y.val := by
    apply u.injective
    rw [map_mul, hy, show u _ = c (u y.val) from regroup_conj L R y.val, hy, ← hx]
    change (algebraMap E K e * algebraMap L K 1) ⊗ₜ[ℚ] (1 : R) = _
    rw [map_one, mul_one]
  let w := Units.map (tensorNorm ℚ E SL) y
  have hw : algebraMap ℚ SL (Algebra.norm ℚ e) = w.val * τ w.val := by
    rw [← norm_scalar L R e, he, map_mul, tensorNorm_naturality]
    rfl
  let j : R →ₐ[ℚ] SL := Algebra.TensorProduct.includeRight
  refine ⟨Units.map (Algebra.TensorProduct.comm ℚ L R).toMonoidHom w, j.injective ?_⟩
  change j _ = j (tensorNorm ℚ L R w.val)
  rw [j.commutes, hw]
  exact (includeRight_tensorNorm_quadratic w.val).symm

open Langlands.CentralSimple Langlands.CentralDivision CentralSimpleUnitaryData

variable {A : Type} [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {γ : D.rationalInvolution.similitudes}

/-- The absolute norm of the reduced norm of a rational element represented by
an involution norm over `R` passes the auxiliary quadratic norm test. -/
theorem exists_norm_of_gram (D : CentralSimpleUnitaryData E K A n) (a : A) (e : E)
    (he : harrisFieldNorm D a = algebraMap E K e) (g : (R ⊗[ℚ] A)ˣ)
    (hg : (1 : R) ⊗ₜ[ℚ] a = D.rationalInvolution.baseChange R g.val * g.val) :
    ∃ z : (R ⊗[ℚ] L)ˣ, algebraMap ℚ R (Algebra.norm ℚ e) = Algebra.norm R z.val := by
  let j := harrisCenterScalarEquiv (E := E) (F := K) R
  let t := Algebra.TensorProduct.comm ℚ R K
  let y := Units.map (harrisRelativeNorm D R).toMonoidHom g
  let x := Units.map t.toMonoidHom (Units.map j.toMonoidHom y)
  have h := congrArg (harrisRelativeNorm D R) hg
  rw [harrisRelativeNorm_diagonal, he, map_mul, harrisRelativeNorm_involution] at h
  have ht (z : R ⊗[ℚ] K) :
      t (harrisRationalCenterConjugation (E := E) R z) = c (t z) := by
    induction z using TensorProduct.inductionOn with
    | tmul r k => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  apply exists_norm_of_center L R e x
  have h' := congrArg t (congrArg j h)
  rw [map_mul j, harrisCenterScalarEquiv_conj, map_mul t, ht, mul_comm] at h'
  rw [show (1 : E ⊗[ℚ] R) = (1 : E) ⊗ₜ[ℚ] (1 : R) from rfl,
    harrisCenterScalarEquiv_tmul, one_smul] at h'
  exact h'

/-- An involution norm over the coefficient field has trivial local parity. -/
theorem evenAt_of_gram (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (b : VirtualChange (D := D) γ) (g : (R ⊗[ℚ] A)ˣ)
    (hg : (1 : R) ⊗ₜ[ℚ] b.value = D.rationalInvolution.baseChange R g.val * g.val) :
    b.EvenAt L R 1 := by
  let := D.finite
  let := D.simple
  let := D.central
  let := D.similitudeSubfieldField γ hD
  let M := D.similitudeSubfield γ
  have hK : Module.finrank K M = reducedDegree K A := by
    let := D.divisionRingOfIsDivision hD
    let x := (D.rationalInvolution.underlyingUnit γ : A)
    have hx : Module.finrank K M = (minpoly K x).natDegree :=
      residueGeneratorSubalgebra_finrank K A x
    rw [hx, minpoly_eq_reducedCharpoly_of_separable x hreg, reducedCharpoly_natDegree]
  let u := Units.map M.val.toMonoidHom b.val
  obtain ⟨e, he⟩ := exists_harrisFieldNorm_fixed_unit D u b.property
  obtain ⟨z, hz⟩ := exists_norm_of_gram L R D b.value e.val he g hg
  refine ⟨e.val, z, ?_, hz⟩
  rw [Units.val_one, map_one, map_one, one_mul, ← he]
  exact reducedNorm_eq_field_norm K A M.val hK b.val.val

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualChange
