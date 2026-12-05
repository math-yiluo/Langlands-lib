import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.GradedMonoid

/-! # Comodules over a group algebra are graded

For a commutative ring `R` and a type `M`, the module `R[M] = AddMonoidAlgebra R M` is a
coalgebra with `Δ e^m = e^m ⊗ e^m` and `ε e^m = 1`, where `e^m` is the basis element
`AddMonoidAlgebra.single m 1`. A comodule over `R[M]` is an `R`-module `V` with a coaction
`ζ : V → R[M] ⊗ V` that is coassociative and counital. Its weight submodule of weight `m`
consists of the `v` with `ζ v = e^m ⊗ v`. The statements about algebras and bialgebras take `M`
to be an additive monoid, so that `R[M]` is the monoid algebra.

* `IsComodule ζ`: coassociativity and the counit law.
* `weightSubmodule ζ m`; `components ζ : V →ₗ[R] M →₀ V`, the coefficients of `ζ v`;
  `weightProj ζ m`, the coefficient of weight `m`.
* `sum_components`, `components_apply_mem`: every vector is the sum of its components, and the
  component of weight `m` lies in the weight submodule of weight `m`.
* `decomposition`, `isInternal`: `V` is the direct sum of its weight submodules.
* `one_mem_weightSubmodule`, `mul_mem_weightSubmodule`, `gradedMonoid`, `components_mul`: if `V`
  is an `R`-algebra and `ζ` an algebra homomorphism, the weight submodules form an algebra
  grading.
* `coaction r`: for a bialgebra `H` and a bialgebra homomorphism `r : H → R[M]`, the algebra
  homomorphism `(r ⊗ id) ∘ Δ`, a coaction (`isComodule_coaction`).
* `IsCentral r`: the coactions `(r ⊗ id) ∘ Δ` and `(id ⊗ r) ∘ Δ` agree up to the swap of
  factors. Then the comultiplication of a vector of weight `m` has weight `m` in both tensor
  factors (`rTensor_weightProj_comul`, `lTensor_weightProj_comul`).

The weight decomposition of comodules and the algebra grading follow SGA 3, Exp. I, 4.7.3 and
Corollary 4.7.3.1; the statements about bialgebras are derived from the definitions. The paired
Markdown page gives the sources and the geometric reading.
-/

noncomputable section

universe u v w

open TensorProduct

namespace Langlands.RingTheory.GroupAlgebraComodule

variable {R : Type u} [CommRing R] {M : Type v}
  {V : Type w} [AddCommMonoid V] [Module R V]

variable (R M V) in
open scoped Classical in
/-- The identification `R[M] ⊗ V ≃ (M →₀ V)` by coefficients. -/
def tensorCoeffEquiv : AddMonoidAlgebra R M ⊗[R] V ≃ₗ[R] (M →₀ V) :=
  TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv R) (LinearEquiv.refl R V) ≪≫ₗ
    finsuppScalarLeft R V M

@[simp]
theorem tensorCoeffEquiv_single_tmul (m : M) (r : R) (x : V) :
    tensorCoeffEquiv R M V (AddMonoidAlgebra.single m r ⊗ₜ x) = Finsupp.single m (r • x) := by
  classical
  have hc : AddMonoidAlgebra.coeffLinearEquiv R (AddMonoidAlgebra.single m r) =
      Finsupp.single m r := rfl
  ext m'
  simp only [tensorCoeffEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, finsuppScalarLeft_apply_tmul_apply, hc]
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

theorem tensorCoeffEquiv_symm_single (m : M) (x : V) :
    (tensorCoeffEquiv R M V).symm (Finsupp.single m x) = AddMonoidAlgebra.single m 1 ⊗ₜ x := by
  rw [LinearEquiv.symm_apply_eq, tensorCoeffEquiv_single_tmul, one_smul]

theorem tensorCoeffEquiv_symm_apply (f : M →₀ V) :
    (tensorCoeffEquiv R M V).symm f = f.sum fun m x => AddMonoidAlgebra.single m 1 ⊗ₜ x := by
  conv_lhs => rw [← f.sum_single]
  rw [map_finsuppSum]
  simp only [tensorCoeffEquiv_symm_single]

/-- A coaction of `R[M]` on `V` is coassociative and counital. -/
structure IsComodule (ζ : V →ₗ[R] AddMonoidAlgebra R M ⊗[R] V) : Prop where
  coassoc : (TensorProduct.assoc R _ _ V).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := AddMonoidAlgebra R M)).rTensor V ∘ₗ ζ =
    ζ.lTensor (AddMonoidAlgebra R M) ∘ₗ ζ
  counit : (TensorProduct.lid R V).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := AddMonoidAlgebra R M)).rTensor V ∘ₗ ζ = LinearMap.id

section Weights

variable (ζ : V →ₗ[R] AddMonoidAlgebra R M ⊗[R] V)

/-- The weight submodule of weight `m`: the vectors `v` with `ζ v = e^m ⊗ v`. -/
def weightSubmodule (m : M) : Submodule R V :=
  LinearMap.eqLocus ζ (TensorProduct.mk R (AddMonoidAlgebra R M) V (AddMonoidAlgebra.single m 1))

theorem mem_weightSubmodule {m : M} {x : V} :
    x ∈ weightSubmodule ζ m ↔ ζ x = AddMonoidAlgebra.single m 1 ⊗ₜ x :=
  Iff.rfl

/-- The coefficients of `ζ v`, as an element of `M →₀ V`. -/
def components : V →ₗ[R] M →₀ V :=
  (tensorCoeffEquiv R M V).toLinearMap ∘ₗ ζ

/-- The component of weight `m`. -/
def weightProj (m : M) : V →ₗ[R] V :=
  Finsupp.lapply m ∘ₗ components ζ

theorem weightProj_apply (m : M) (x : V) : weightProj ζ m x = components ζ x m :=
  rfl

theorem coaction_eq_sum (x : V) :
    ζ x = (components ζ x).sum fun m y => AddMonoidAlgebra.single m 1 ⊗ₜ y := by
  rw [← tensorCoeffEquiv_symm_apply]
  simp [components]

theorem components_of_mem {m : M} {x : V} (hx : x ∈ weightSubmodule ζ m) :
    components ζ x = Finsupp.single m x := by
  rw [components, LinearMap.comp_apply, LinearEquiv.coe_coe, (mem_weightSubmodule ζ).1 hx,
    tensorCoeffEquiv_single_tmul, one_smul]

theorem weightProj_of_mem {m : M} {x : V} (hx : x ∈ weightSubmodule ζ m) (m' : M) :
    weightProj ζ m' x = Finsupp.single m x m' := by
  rw [weightProj_apply, components_of_mem ζ hx]

variable {ζ}

theorem sum_components (hζ : IsComodule ζ) (x : V) :
    (components ζ x).sum (fun _ y => y) = x := by
  have h := LinearMap.congr_fun hζ.counit x
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
  rw [coaction_eq_sum ζ x, map_finsuppSum, map_finsuppSum] at h
  simpa [AddMonoidAlgebra.counit_single] using h

theorem components_apply_mem (hζ : IsComodule ζ) (x : V) (m : M) :
    components ζ x m ∈ weightSubmodule ζ m := by
  classical
  have h := LinearMap.congr_fun hζ.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [coaction_eq_sum ζ x] at h
  simp only [map_finsuppSum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
    AddMonoidAlgebra.lsingle_apply, TensorProduct.assoc_tmul] at h
  have h' := congrArg (fun z => tensorCoeffEquiv R M _ z m) h
  simp only [map_finsuppSum, tensorCoeffEquiv_single_tmul, one_smul, Finsupp.sum_apply,
    Finsupp.single_apply] at h'
  rw [Finsupp.sum_ite_eq', Finsupp.sum_ite_eq'] at h'
  by_cases hm : m ∈ (components ζ x).support
  · simp only [hm, ↓reduceIte] at h'
    exact (mem_weightSubmodule ζ).2 h'.symm
  · rw [Finsupp.notMem_support_iff.1 hm]
    exact zero_mem _

theorem weightProj_mem (hζ : IsComodule ζ) (m : M) (x : V) :
    weightProj ζ m x ∈ weightSubmodule ζ m :=
  components_apply_mem hζ x m

theorem components_components (hζ : IsComodule ζ) (x : V) (m : M) :
    components ζ (components ζ x m) = Finsupp.single m (components ζ x m) :=
  components_of_mem ζ (components_apply_mem hζ x m)

section Decomposition

variable [DecidableEq M]

/-- The weight decomposition of `x`, as an element of `⨁ m, V_m`. -/
def decompose (hζ : IsComodule ζ) (x : V) : DirectSum M fun m => weightSubmodule ζ m :=
  ∑ m ∈ (components ζ x).support,
    DirectSum.of (fun m => weightSubmodule ζ m) m ⟨components ζ x m, components_apply_mem hζ x m⟩

theorem coe_decompose_apply (hζ : IsComodule ζ) (x : V) (m : M) :
    ((decompose hζ x m : weightSubmodule ζ m) : V) = components ζ x m := by
  rw [decompose, DFinsupp.finsetSum_apply, Submodule.coe_sum, Finset.sum_eq_single m]
  · rw [DirectSum.of_eq_same]
  · intro b _ hb
    rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hb), Submodule.coe_zero]
  · intro hm
    rw [DirectSum.of_eq_same]
    exact Finsupp.notMem_support_iff.1 hm

/-- `V` is the direct sum of its weight submodules. -/
@[instance_reducible]
def decomposition (hζ : IsComodule ζ) : DirectSum.Decomposition (weightSubmodule ζ) where
  decompose' := decompose hζ
  left_inv x := by
    rw [decompose, map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact sum_components hζ x
  right_inv d := by
    refine DFinsupp.ext fun m => Subtype.ext ?_
    rw [coe_decompose_apply]
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      rw [DirectSum.coeAddMonoidHom_of, components_of_mem ζ y.2]
      by_cases him : i = m
      · subst him
        rw [Finsupp.single_eq_same, DirectSum.of_eq_same]
      · rw [Finsupp.single_eq_of_ne (Ne.symm him), DirectSum.of_eq_of_ne _ _ _ (Ne.symm him),
          Submodule.coe_zero]
    | add a b ha hb =>
      rw [map_add, map_add, Finsupp.add_apply, ha, hb, DirectSum.add_apply, Submodule.coe_add]

theorem isInternal (hζ : IsComodule ζ) : DirectSum.IsInternal (weightSubmodule ζ) :=
  letI := decomposition hζ
  DirectSum.Decomposition.isInternal _

end Decomposition

end Weights

section Algebra

variable [AddMonoid M] {A : Type w} [Semiring A] [Algebra R A]
  (ζ : A →ₐ[R] AddMonoidAlgebra R M ⊗[R] A)

theorem one_mem_weightSubmodule : (1 : A) ∈ weightSubmodule ζ.toLinearMap 0 := by
  rw [mem_weightSubmodule, AlgHom.toLinearMap_apply, map_one, Algebra.TensorProduct.one_def,
    AddMonoidAlgebra.one_def]

theorem mul_mem_weightSubmodule {m m' : M} {x y : A} (hx : x ∈ weightSubmodule ζ.toLinearMap m)
    (hy : y ∈ weightSubmodule ζ.toLinearMap m') :
    x * y ∈ weightSubmodule ζ.toLinearMap (m + m') := by
  rw [mem_weightSubmodule] at hx hy ⊢
  rw [AlgHom.toLinearMap_apply] at hx hy ⊢
  rw [map_mul, hx, hy, Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single,
    one_mul]

/-- The weight submodules of a comodule algebra form a graded monoid. -/
theorem gradedMonoid : SetLike.GradedMonoid (weightSubmodule ζ.toLinearMap) where
  one_mem := one_mem_weightSubmodule ζ
  mul_mem _ _ _ _ hx hy := mul_mem_weightSubmodule ζ hx hy

theorem components_one : components ζ.toLinearMap 1 = Finsupp.single 0 1 :=
  components_of_mem _ (one_mem_weightSubmodule ζ)

variable {ζ}

theorem components_mul (hζ : IsComodule ζ.toLinearMap) (x y : A) :
    components ζ.toLinearMap (x * y) = (components ζ.toLinearMap x).sum fun m a =>
      (components ζ.toLinearMap y).sum fun m' b => Finsupp.single (m + m') (a * b) := by
  conv_lhs => rw [← sum_components hζ x, ← sum_components hζ y]
  rw [Finsupp.sum_mul, map_finsuppSum]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Finsupp.mul_sum, map_finsuppSum]
  refine Finsupp.sum_congr fun m' _ => ?_
  exact components_of_mem _
    (mul_mem_weightSubmodule ζ (components_apply_mem hζ x m) (components_apply_mem hζ y m'))

end Algebra

section Bialgebra

variable [AddMonoid M] {H : Type w} [Semiring H] [Bialgebra R H]
  (r : H →ₐc[R] AddMonoidAlgebra R M)

/-- The coaction `(r ⊗ id) ∘ Δ` of `R[M]` on a bialgebra `H` defined by a bialgebra
homomorphism `r : H → R[M]`. -/
def coaction : H →ₐ[R] AddMonoidAlgebra R M ⊗[R] H :=
  (Algebra.TensorProduct.map (r : H →ₐ[R] AddMonoidAlgebra R M) (AlgHom.id R H)).comp
    (Bialgebra.comulAlgHom R H)

theorem coaction_apply (x : H) :
    coaction r x = (r : H →ₗ[R] AddMonoidAlgebra R M).rTensor H (Coalgebra.comul x) :=
  rfl

theorem coaction_toLinearMap :
    (coaction r).toLinearMap =
      (r : H →ₗ[R] AddMonoidAlgebra R M).rTensor H ∘ₗ Coalgebra.comul := by
  ext x
  rfl

theorem isComodule_coaction : IsComodule (coaction r).toLinearMap := by
  rw [coaction_toLinearMap]
  set ρ : H →ₗ[R] AddMonoidAlgebra R M := (r : H →ₗ[R] AddMonoidAlgebra R M)
  have h1 : (Coalgebra.comul (R := R) (A := AddMonoidAlgebra R M)) ∘ₗ ρ =
      TensorProduct.map ρ ρ ∘ₗ Coalgebra.comul :=
    (CoalgHomClass.map_comp_comul r).symm
  have h2 : (Coalgebra.counit (R := R) (A := AddMonoidAlgebra R M)) ∘ₗ ρ = Coalgebra.counit :=
    CoalgHomClass.counit_comp r
  constructor
  · refine LinearMap.ext fun x => ?_
    calc TensorProduct.assoc R _ _ H ((Coalgebra.comul (R := R)
          (A := AddMonoidAlgebra R M)).rTensor H (ρ.rTensor H (Coalgebra.comul x)))
        = TensorProduct.assoc R _ _ H ((TensorProduct.map ρ ρ).rTensor H
            ((Coalgebra.comul (R := R) (A := H)).rTensor H (Coalgebra.comul x))) := by
          rw [← LinearMap.rTensor_comp_apply, h1, LinearMap.rTensor_comp_apply]
      _ = TensorProduct.map ρ (ρ.rTensor H) (TensorProduct.assoc R H H H
            ((Coalgebra.comul (R := R) (A := H)).rTensor H (Coalgebra.comul x))) :=
          (TensorProduct.map_map_assoc ρ ρ (LinearMap.id : H →ₗ[R] H) _).symm
      _ = TensorProduct.map ρ (ρ.rTensor H)
            ((Coalgebra.comul (R := R) (A := H)).lTensor H (Coalgebra.comul x)) := by
          rw [Coalgebra.coassoc_apply]
      _ = TensorProduct.map ρ (ρ.rTensor H ∘ₗ Coalgebra.comul) (Coalgebra.comul x) :=
          LinearMap.map_lTensor _ _ _ _ _
      _ = (ρ.rTensor H ∘ₗ Coalgebra.comul).lTensor (AddMonoidAlgebra R M)
            (ρ.rTensor H (Coalgebra.comul x)) :=
          (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor (f := ρ)
            (g := ρ.rTensor H ∘ₗ Coalgebra.comul)) _).symm
  · refine LinearMap.ext fun x => ?_
    calc TensorProduct.lid R H ((Coalgebra.counit (R := R)
          (A := AddMonoidAlgebra R M)).rTensor H (ρ.rTensor H (Coalgebra.comul x)))
        = TensorProduct.lid R H ((Coalgebra.counit (R := R) (A := H)).rTensor H
            (Coalgebra.comul x)) := by
          rw [← LinearMap.rTensor_comp_apply, h2]
      _ = x := by
          rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- `r` is central: the coactions `(r ⊗ id) ∘ Δ` and `(id ⊗ r) ∘ Δ` agree after the swap of
tensor factors. -/
def IsCentral : Prop :=
  (TensorProduct.comm R H (AddMonoidAlgebra R M)).toLinearMap ∘ₗ
      (r : H →ₗ[R] AddMonoidAlgebra R M).lTensor H ∘ₗ Coalgebra.comul =
    (r : H →ₗ[R] AddMonoidAlgebra R M).rTensor H ∘ₗ Coalgebra.comul

/-- The comultiplication is a map of comodules for the coaction on the first tensor factor. -/
theorem assoc_rTensor_coaction_comul (x : H) :
    TensorProduct.assoc R _ H H ((coaction r).toLinearMap.rTensor H (Coalgebra.comul x)) =
      (Coalgebra.comul (R := R) (A := H)).lTensor (AddMonoidAlgebra R M)
        (coaction r x) := by
  rw [coaction_toLinearMap, coaction_apply]
  set ρ : H →ₗ[R] AddMonoidAlgebra R M := (r : H →ₗ[R] AddMonoidAlgebra R M)
  calc TensorProduct.assoc R _ H H ((ρ.rTensor H ∘ₗ Coalgebra.comul).rTensor H
        (Coalgebra.comul x))
      = TensorProduct.assoc R _ H H ((ρ.rTensor H).rTensor H
          ((Coalgebra.comul (R := R) (A := H)).rTensor H (Coalgebra.comul x))) := by
        rw [LinearMap.rTensor_comp_apply]
    _ = TensorProduct.map ρ (TensorProduct.map LinearMap.id LinearMap.id)
          (TensorProduct.assoc R H H H
            ((Coalgebra.comul (R := R) (A := H)).rTensor H (Coalgebra.comul x))) :=
        (TensorProduct.map_map_assoc ρ (LinearMap.id : H →ₗ[R] H)
          (LinearMap.id : H →ₗ[R] H) _).symm
    _ = ρ.rTensor (H ⊗[R] H)
          ((Coalgebra.comul (R := R) (A := H)).lTensor H (Coalgebra.comul x)) := by
        rw [Coalgebra.coassoc_apply, TensorProduct.map_id]
        rfl
    _ = (Coalgebra.comul (R := R) (A := H)).lTensor (AddMonoidAlgebra R M)
          (ρ.rTensor H (Coalgebra.comul x)) :=
        (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor (f := ρ)
          (g := Coalgebra.comul (R := R) (A := H))) _).trans
          (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor (f := ρ)
            (g := Coalgebra.comul (R := R) (A := H))) _).symm

variable {r}

/-- If `h` has weight `m`, then `Δ h` has weight `m` in the first tensor factor. -/
theorem rTensor_coaction_comul_of_mem {m : M} {h : H}
    (hh : h ∈ weightSubmodule (coaction r).toLinearMap m) :
    (coaction r).toLinearMap.rTensor H (Coalgebra.comul h) =
      (TensorProduct.assoc R _ H H).symm (AddMonoidAlgebra.single m 1 ⊗ₜ Coalgebra.comul h) := by
  rw [LinearEquiv.eq_symm_apply, assoc_rTensor_coaction_comul]
  rw [← AlgHom.toLinearMap_apply, (mem_weightSubmodule _).1 hh, LinearMap.lTensor_tmul]

omit [AddMonoid M] in
private theorem leftComm_assoc_comm_assoc_symm {N : Type w} [AddCommMonoid N] [Module R N]
    (a : AddMonoidAlgebra R M) (t : N ⊗[R] N) :
    TensorProduct.leftComm R N (AddMonoidAlgebra R M) N (TensorProduct.assoc R N _ N
      ((TensorProduct.comm R (AddMonoidAlgebra R M) N).toLinearMap.rTensor N
        ((TensorProduct.assoc R _ N N).symm (a ⊗ₜ t)))) = a ⊗ₜ t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

/-- If `r` is central and `h` has weight `m`, then `Δ h` has weight `m` in the second tensor
factor. -/
theorem lTensor_coaction_comul_of_mem (hr : IsCentral r) {m : M} {h : H}
    (hh : h ∈ weightSubmodule (coaction r).toLinearMap m) :
    (coaction r).toLinearMap.lTensor H (Coalgebra.comul h) =
      (TensorProduct.leftComm R H (AddMonoidAlgebra R M) H).symm
        (AddMonoidAlgebra.single m 1 ⊗ₜ Coalgebra.comul h) := by
  set ρ : H →ₗ[R] AddMonoidAlgebra R M := (r : H →ₗ[R] AddMonoidAlgebra R M)
  have hlt : ρ.lTensor H ∘ₗ Coalgebra.comul =
      (TensorProduct.comm R (AddMonoidAlgebra R M) H).toLinearMap ∘ₗ
        (coaction r).toLinearMap := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← TensorProduct.comm_comm R (AddMonoidAlgebra R M) H (ρ.lTensor H (Coalgebra.comul x))]
    congr 1
    exact LinearMap.congr_fun hr x
  have key : (coaction r).toLinearMap.lTensor H (Coalgebra.comul h) =
      TensorProduct.assoc R H _ H
        ((TensorProduct.comm R (AddMonoidAlgebra R M) H).toLinearMap.rTensor H
          ((coaction r).toLinearMap.rTensor H (Coalgebra.comul h))) := by
    calc (coaction r).toLinearMap.lTensor H (Coalgebra.comul h)
        = (ρ.rTensor H).lTensor H ((Coalgebra.comul (R := R) (A := H)).lTensor H
            (Coalgebra.comul h)) := by
          rw [coaction_toLinearMap, LinearMap.lTensor_comp_apply]
      _ = TensorProduct.map LinearMap.id (TensorProduct.map ρ LinearMap.id)
            (TensorProduct.assoc R H H H
              ((Coalgebra.comul (R := R) (A := H)).rTensor H (Coalgebra.comul h))) := by
          rw [Coalgebra.coassoc_apply]
          rfl
      _ = TensorProduct.assoc R H _ H ((ρ.lTensor H).rTensor H
            ((Coalgebra.comul (R := R) (A := H)).rTensor H (Coalgebra.comul h))) :=
          TensorProduct.map_map_assoc (LinearMap.id : H →ₗ[R] H) ρ (LinearMap.id : H →ₗ[R] H) _
      _ = TensorProduct.assoc R H _ H
            ((TensorProduct.comm R (AddMonoidAlgebra R M) H).toLinearMap.rTensor H
              ((coaction r).toLinearMap.rTensor H (Coalgebra.comul h))) := by
          rw [← LinearMap.rTensor_comp_apply, hlt, LinearMap.rTensor_comp_apply]
  rw [key, rTensor_coaction_comul_of_mem hh, LinearEquiv.eq_symm_apply,
    leftComm_assoc_comm_assoc_symm]

omit [AddMonoid M] in
private theorem rTensor_coeff_assoc_symm [DecidableEq M] {N : Type w} [AddCommMonoid N]
    [Module R N] (m m' : M) (t : N ⊗[R] N) :
    (Finsupp.lapply m' ∘ₗ (tensorCoeffEquiv R M N).toLinearMap).rTensor N
        ((TensorProduct.assoc R _ N N).symm (AddMonoidAlgebra.single m 1 ⊗ₜ t)) =
      if m = m' then t else 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, tensorCoeffEquiv_single_tmul, one_smul, Finsupp.lapply_apply,
      Finsupp.single_apply]
    split_ifs <;> simp
  | add x y hx hy =>
    rw [tmul_add, map_add, map_add, hx, hy]
    split_ifs <;> simp

omit [AddMonoid M] in
private theorem lTensor_coeff_leftComm_symm [DecidableEq M] {N : Type w} [AddCommMonoid N]
    [Module R N] (m m' : M) (t : N ⊗[R] N) :
    (Finsupp.lapply m' ∘ₗ (tensorCoeffEquiv R M N).toLinearMap).lTensor N
        ((TensorProduct.leftComm R N (AddMonoidAlgebra R M) N).symm
          (AddMonoidAlgebra.single m 1 ⊗ₜ t)) =
      if m = m' then t else 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.leftComm_symm_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, tensorCoeffEquiv_single_tmul, one_smul, Finsupp.lapply_apply,
      Finsupp.single_apply]
    split_ifs <;> simp
  | add x y hx hy =>
    rw [tmul_add, map_add, map_add, hx, hy]
    split_ifs <;> simp

/-- If `h` has weight `m`, then the weight `m'` part of the first tensor factor of `Δ h` is
`Δ h` when `m' = m` and `0` otherwise. -/
theorem rTensor_weightProj_comul [DecidableEq M] {m : M} {h : H}
    (hh : h ∈ weightSubmodule (coaction r).toLinearMap m) (m' : M) :
    (weightProj (coaction r).toLinearMap m').rTensor H (Coalgebra.comul h) =
      if m = m' then Coalgebra.comul h else 0 := by
  have hP : weightProj (coaction r).toLinearMap m' =
      (Finsupp.lapply m' ∘ₗ (tensorCoeffEquiv R M H).toLinearMap) ∘ₗ (coaction r).toLinearMap :=
    rfl
  rw [hP, LinearMap.rTensor_comp_apply, rTensor_coaction_comul_of_mem hh,
    rTensor_coeff_assoc_symm]

/-- If `r` is central and `h` has weight `m`, then the weight `m'` part of the second tensor
factor of `Δ h` is `Δ h` when `m' = m` and `0` otherwise. -/
theorem lTensor_weightProj_comul [DecidableEq M] (hr : IsCentral r) {m : M} {h : H}
    (hh : h ∈ weightSubmodule (coaction r).toLinearMap m) (m' : M) :
    (weightProj (coaction r).toLinearMap m').lTensor H (Coalgebra.comul h) =
      if m = m' then Coalgebra.comul h else 0 := by
  have hP : weightProj (coaction r).toLinearMap m' =
      (Finsupp.lapply m' ∘ₗ (tensorCoeffEquiv R M H).toLinearMap) ∘ₗ (coaction r).toLinearMap :=
    rfl
  rw [hP, LinearMap.lTensor_comp_apply, lTensor_coaction_comul_of_mem hr hh,
    lTensor_coeff_leftComm_symm]

end Bialgebra

end Langlands.RingTheory.GroupAlgebraComodule
