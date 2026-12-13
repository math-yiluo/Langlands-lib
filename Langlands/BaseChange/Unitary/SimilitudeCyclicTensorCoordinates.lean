import Langlands.BaseChange.Unitary.SimilitudeCyclicTensorNorm
import Langlands.BaseChange.Unitary.SimilitudeCyclicTensorHilbert90
import Langlands.BaseChange.CyclicAlgebraHilbert90

/-! # Fixed units and coboundaries in cyclic scalar extensions -/

noncomputable section

open NumberField Langlands.Global
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

variable {k L R S T : Type} [Field k] [Field L] [Algebra k L] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Field T] [Algebra k T] {σ : L ≃ₐ[k] L} {l : ℕ}

/-- The generator on the right tensor factor, acting on units. -/
abbrev cyclicTensorSigma (R : Type) [CommRing R] [Algebra k R] (σ : L ≃ₐ[k] L) :
    (R ⊗[k] L)ˣ →* (R ⊗[k] L)ˣ :=
  Units.map (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) σ).toMonoidHom

theorem cyclicTensorSigma_naturality (f : R →ₐ[k] S) (σ : L ≃ₐ[k] L) (x : (R ⊗[k] L)ˣ) :
    Units.map (Algebra.TensorProduct.map f (AlgHom.id k L)).toMonoidHom (cyclicTensorSigma R σ x) =
    cyclicTensorSigma S σ (Units.map (Algebra.TensorProduct.map f (AlgHom.id k L)).toMonoidHom x) := by
  apply Units.ext
  change Algebra.TensorProduct.map f (AlgHom.id k L)
    (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) σ x.val) =
    Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) σ
      (Algebra.TensorProduct.map f (AlgHom.id k L) x.val)
  induction x.val with
  | tmul _ _ => rfl
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]

/-- Fixed elements after arbitrary scalar extension. This uses the exact
sequence of the generator minus the identity, as in `isCyclicAlgebra_tensorCongr`. -/
theorem exists_scalar_of_cyclicTensor_fixed (h : IsCyclicAlgebra σ l) (x : R ⊗[k] L)
    (hx : Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) σ x = x) :
    ∃ r : R, algebraMap R (R ⊗[k] L) r = x := by
  let f := Algebra.linearMap k L
  let g := σ.toLinearMap - LinearMap.id
  have hex : Function.Exact f g := by
    intro z
    constructor
    · exact fun hz => h.2.2.2.2 z (sub_eq_zero.mp hz)
    · rintro ⟨c, rfl⟩
      exact sub_eq_zero.mpr (σ.commutes c)
  have he : σ.toLinearMap.lTensor R x = x := by
    refine Eq.trans ?_ hx
    clear hx
    induction x with
    | tmul _ _ => rfl
    | add z w hz hw => rw [map_add, hz, hw, map_add]
  have hg : g.lTensor R x = 0 := by
    unfold g
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_id,
      LinearMap.sub_apply, LinearMap.id_apply, he, sub_self]
  obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact R hex x).mp hg
  refine ⟨TensorProduct.rid k R y, ?_⟩
  clear hx he hg
  induction y with
  | tmul a b =>
    rw [TensorProduct.rid_tmul, LinearMap.lTensor_tmul]
    change (b • a) ⊗ₜ[k] (1 : L) = a ⊗ₜ[k] algebraMap k L b
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add]

theorem cyclicTensor_scalar_injective : Function.Injective (algebraMap R (R ⊗[k] L)) :=
  Algebra.TensorProduct.includeLeft_injective (A := R) (S := k) (algebraMap k L).injective

/-- A fixed unit comes from a unit, since its inverse is also fixed. -/
theorem exists_unit_of_cyclicTensor_fixed (h : IsCyclicAlgebra σ l) (x : (R ⊗[k] L)ˣ)
    (hx : cyclicTensorSigma R σ x = x) :
    ∃ r : Rˣ, Units.map (algebraMap R (R ⊗[k] L)) r = x := by
  obtain ⟨a, ha⟩ := exists_scalar_of_cyclicTensor_fixed h x.val (congrArg Units.val hx)
  have hi : cyclicTensorSigma R σ x⁻¹ = x⁻¹ := by rw [map_inv, hx]
  obtain ⟨b, hb⟩ := exists_scalar_of_cyclicTensor_fixed h (x⁻¹).val (congrArg Units.val hi)
  have hab : a * b = 1 := by
    apply cyclicTensor_scalar_injective (k := k) (L := L)
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, Units.ext ha⟩

/-- The unit form of Hilbert 90 for a specified coefficient algebra. -/
def CyclicTensorHilbert90 (R : Type) [CommRing R] [Algebra k R] (σ : L ≃ₐ[k] L) : Prop :=
  ∀ x : (R ⊗[k] L)ˣ, Algebra.norm R x.val = 1 →
    ∃ y : (R ⊗[k] L)ˣ, y / cyclicTensorSigma R σ y = x

theorem cyclicTensorHilbert90_field [Algebra.IsSeparable k L] (h : IsCyclicAlgebra σ l) :
    CyclicTensorHilbert90 T σ := by
  exact (TraceFormula.isCyclicAlgebra_tensorCongr (K := T) σ l h).exists_unit_div_sigma_eq_of_algebraNorm_eq_one

variable [FiniteDimensional k L]

theorem CyclicTensorHilbert90.of_equiv (f : R ≃ₐ[k] S) (h : CyclicTensorHilbert90 S σ) :
    CyclicTensorHilbert90 R σ := by
  intro x hx
  let e := Algebra.TensorProduct.congr f (AlgEquiv.refl : L ≃ₐ[k] L)
  let u := Units.map e.toMonoidHom
  have hu : Algebra.norm S (u x).val = 1 := by
    exact (CentralSimple.norm_baseChange_naturality (Module.finBasis k L) f.toAlgHom x.val).trans
      (by rw [hx, map_one])
  obtain ⟨z, hz⟩ := h (u x) hu
  let y := Units.map e.symm.toMonoidHom z
  have hy : u y = z := Units.ext (e.apply_symm_apply _)
  refine ⟨y, ?_⟩
  apply Units.map_injective e.injective
  change u _ = u x
  rw [map_div, show u (cyclicTensorSigma R σ y) = cyclicTensorSigma S σ (u y) from
    cyclicTensorSigma_naturality f.toAlgHom σ y, hy, hz]

theorem cyclicTensorHilbert90_adeles [NumberField k] [NumberField T] (h : IsCyclicAlgebra σ l) :
    CyclicTensorHilbert90 (T ⊗[k] Adeles k) σ := by
  let : Algebra k (Adeles T) := Algebra.compHom (Adeles T) (algebraMap k T)
  let : IsScalarTower k T (Adeles T) := IsScalarTower.of_algebraMap_eq' rfl
  exact CyclicTensorHilbert90.of_equiv ((numberFieldAdeleTensorEquiv k T).restrictScalars k)
    (exists_unit_div_sigma_of_adeleNorm_eq_one h)

end Langlands.BaseChange.Unitary
