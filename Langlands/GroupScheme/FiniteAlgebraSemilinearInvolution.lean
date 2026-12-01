import Langlands.GroupScheme.FiniteAlgebraUnitPointTopology

/-! # Semilinear anti-involutions on the points of a finite-algebra unit group

Let `k` be a field with an involutive automorphism `c`, and `σ` an additive map of a
`k`-algebra `A` that reverses multiplication, fixes `1`, is `c`-semilinear and involutive
(an involution of the second kind when `c ≠ 1`). For commutative `k`-algebras `R`, `R'` and a
ring isomorphism `κ : R ≃+* R'` that is `c`-semilinear on scalars, `y ⊗ a ↦ κ y ⊗ σ a` is a
well-defined multiplication-reversing bijection `Ψ_κ : R ⊗[k] A → R' ⊗[k] A`. Composing with
inversion gives a group isomorphism `u ↦ Ψ_κ(u)⁻¹` of unit groups, hence of the points of the
unit group scheme `A^×`. It is natural in coefficient changes compatible with `κ`, and a
homeomorphism for the module topologies when `κ` is. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.FiniteAlgebraUnits

universe u

/-- A multiplication-reversing involution of a `k`-algebra `A`, semilinear for an involutive
ring automorphism `conj` of `k`. -/
structure SemilinearInvolution (k A : Type u) [Field k] [Ring A] [Algebra k A] where
  /-- The automorphism of the scalars. -/
  conj : k ≃+* k
  conj_conj (e : k) : conj (conj e) = e
  /-- The underlying additive map. -/
  toAddMonoidHom : A →+ A
  map_one : toAddMonoidHom 1 = 1
  map_mul (a b : A) : toAddMonoidHom (a * b) = toAddMonoidHom b * toAddMonoidHom a
  map_smul (e : k) (a : A) : toAddMonoidHom (e • a) = conj e • toAddMonoidHom a
  involutive (a : A) : toAddMonoidHom (toAddMonoidHom a) = a

namespace SemilinearInvolution

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] (σ : SemilinearInvolution k A)

instance : CoeFun (SemilinearInvolution k A) (fun _ => A → A) := ⟨fun σ => σ.toAddMonoidHom⟩

section TensorMap

variable {R R' S S' : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
  [Algebra k R] [Algebra k R'] [Algebra k S] [Algebra k S']

/-- `κ` is `conj`-semilinear on the scalars of `k`. -/
def IsConjCompatible (κ : R →+* R') : Prop :=
  ∀ e : k, κ (algebraMap k R e) = algebraMap k R' (σ.conj e)

/-- The map `y ⊗ a ↦ κ y ⊗ σ a` on scalar extensions. -/
def tensorMap (κ : R →+* R') (hκ : σ.IsConjCompatible κ) : R ⊗[k] A →+ R' ⊗[k] A :=
  TensorProduct.liftAddHom
    { toFun := fun y => (TensorProduct.mk k R' A (κ y)).toAddMonoidHom.comp σ.toAddMonoidHom
      map_zero' := by
        ext a
        simp
      map_add' := fun y y' => by
        ext a
        simp }
    (fun e y a => by
      change κ (e • y) ⊗ₜ[k] σ a = κ y ⊗ₜ[k] σ (e • a)
      rw [Algebra.smul_def, _root_.map_mul, hκ, ← Algebra.smul_def]
      rw [σ.map_smul, TensorProduct.smul_tmul])

variable {σ}
variable {κ : R →+* R'} (hκ : σ.IsConjCompatible κ)

@[simp] theorem tensorMap_tmul (y : R) (a : A) :
    σ.tensorMap κ hκ (y ⊗ₜ[k] a) = κ y ⊗ₜ[k] σ a := rfl

theorem tensorMap_one : σ.tensorMap κ hκ 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, tensorMap_tmul, _root_.map_one]
  change (1 : R') ⊗ₜ[k] σ.toAddMonoidHom 1 = 1
  rw [σ.map_one]
  rfl

theorem tensorMap_mul (x y : R ⊗[k] A) :
    σ.tensorMap κ hκ (x * y) = σ.tensorMap κ hκ y * σ.tensorMap κ hκ x := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp [add_mul, mul_add, hx, hx']
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp [add_mul, mul_add, hy, hy']
    | tmul s c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, tensorMap_tmul, tensorMap_tmul, tensorMap_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, _root_.map_mul, mul_comm (κ r)]
      change _ ⊗ₜ[k] σ.toAddMonoidHom (a * c) = _ ⊗ₜ[k] (σ.toAddMonoidHom c * σ.toAddMonoidHom a)
      rw [σ.map_mul]

/-- Two compatible maps that are inverse on coefficients give inverse tensor maps. -/
theorem tensorMap_tensorMap {κ' : R' →+* R} (hκ' : σ.IsConjCompatible κ')
    (hinv : ∀ y, κ' (κ y) = y) (x : R ⊗[k] A) :
    σ.tensorMap κ' hκ' (σ.tensorMap κ hκ x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp [hx, hx']
  | tmul y a =>
    rw [tensorMap_tmul, tensorMap_tmul, hinv]
    exact congrArg (y ⊗ₜ[k] ·) (σ.involutive a)

/-- Naturality in coefficient changes intertwining the two compatible maps. -/
theorem map_tensorMap (f : R →ₐ[k] S) (f' : R' →ₐ[k] S') {κS : S →+* S'}
    (hκS : σ.IsConjCompatible κS) (hcomm : ∀ y, f' (κ y) = κS (f y)) (x : R ⊗[k] A) :
    Algebra.TensorProduct.map f' (AlgHom.id k A) (σ.tensorMap κ hκ x) =
      σ.tensorMap κS hκS (Algebra.TensorProduct.map f (AlgHom.id k A) x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp [hx, hx']
  | tmul y a =>
    rw [tensorMap_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      tensorMap_tmul, hcomm]
    rfl

/-- In the coordinates of a `k`-basis of `A`, the tensor map applies `κ` to the coordinates. -/
theorem tensorMap_eq_sum {d : ℕ} (b : Module.Basis (Fin d) k A) (x : R ⊗[k] A) :
    σ.tensorMap κ hκ x =
      ∑ i, κ ((b.baseChange R).repr x i) • ((1 : R') ⊗ₜ[k] σ (b i)) := by
  conv_lhs => rw [← (b.baseChange R).sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    tensorMap_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The unit group map `u ↦ Ψ_κ(u)⁻¹`, whose value is `Ψ_κ(u⁻¹)`. -/
def unitsHom : (R ⊗[k] A)ˣ →* (R' ⊗[k] A)ˣ where
  toFun u :=
    { val := σ.tensorMap κ hκ (u⁻¹ : (R ⊗[k] A)ˣ).val
      inv := σ.tensorMap κ hκ u.val
      val_inv := by rw [← tensorMap_mul, Units.mul_inv, tensorMap_one]
      inv_val := by rw [← tensorMap_mul, Units.inv_mul, tensorMap_one] }
  map_one' := Units.ext (by
    change σ.tensorMap κ hκ ((1 : (R ⊗[k] A)ˣ)⁻¹ : (R ⊗[k] A)ˣ).val = 1
    rw [inv_one, Units.val_one, tensorMap_one])
  map_mul' u v := Units.ext (by
    change σ.tensorMap κ hκ ((u * v)⁻¹ : (R ⊗[k] A)ˣ).val =
      σ.tensorMap κ hκ (u⁻¹ : (R ⊗[k] A)ˣ).val * σ.tensorMap κ hκ (v⁻¹ : (R ⊗[k] A)ˣ).val
    rw [mul_inv_rev, Units.val_mul, tensorMap_mul])

@[simp] theorem unitsHom_val (u : (R ⊗[k] A)ˣ) :
    (unitsHom hκ u).val = σ.tensorMap κ hκ (u⁻¹ : (R ⊗[k] A)ˣ).val := rfl

@[simp] theorem unitsHom_inv_val (u : (R ⊗[k] A)ˣ) :
    ((unitsHom hκ u)⁻¹ : (R' ⊗[k] A)ˣ).val = σ.tensorMap κ hκ u.val := rfl

theorem unitsHom_unitsHom {κ' : R' →+* R} (hκ' : σ.IsConjCompatible κ')
    (hinv : ∀ y, κ' (κ y) = y) (u : (R ⊗[k] A)ˣ) :
    unitsHom hκ' (unitsHom hκ u) = u :=
  Units.ext (by
    rw [unitsHom_val, unitsHom_inv_val, tensorMap_tensorMap hκ hκ' hinv])

theorem map_unitsHom (f : R →ₐ[k] S) (f' : R' →ₐ[k] S') {κS : S →+* S'}
    (hκS : σ.IsConjCompatible κS) (hcomm : ∀ y, f' (κ y) = κS (f y)) (u : (R ⊗[k] A)ˣ) :
    Units.map (Algebra.TensorProduct.map f' (AlgHom.id k A)).toMonoidHom (unitsHom hκ u) =
      unitsHom hκS (Units.map (Algebra.TensorProduct.map f (AlgHom.id k A)).toMonoidHom u) :=
  Units.ext (by
    rw [Units.coe_map, unitsHom_val, unitsHom_val, ← map_inv, Units.coe_map]
    exact map_tensorMap hκ f f' hκS hcomm _)

end TensorMap

section Equiv

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']

theorem isConjCompatible_symm {κ : R ≃+* R'} (hκ : σ.IsConjCompatible κ.toRingHom) :
    σ.IsConjCompatible κ.symm.toRingHom := fun e => by
  apply κ.injective
  change κ (κ.symm (algebraMap k R' e)) = κ (algebraMap k R (σ.conj e))
  rw [RingEquiv.apply_symm_apply]
  have h := hκ (σ.conj e)
  change κ (algebraMap k R (σ.conj e)) = algebraMap k R' (σ.conj (σ.conj e)) at h
  rw [h, σ.conj_conj]

/-- The group isomorphism `u ↦ Ψ_κ(u)⁻¹` of unit groups. -/
def unitsEquiv (κ : R ≃+* R') (hκ : σ.IsConjCompatible κ.toRingHom) :
    (R ⊗[k] A)ˣ ≃* (R' ⊗[k] A)ˣ where
  toFun := unitsHom hκ
  invFun := unitsHom (σ.isConjCompatible_symm hκ)
  left_inv u := unitsHom_unitsHom hκ _ (fun y => κ.symm_apply_apply y) u
  right_inv u := unitsHom_unitsHom _ hκ (fun y => κ.apply_symm_apply y) u
  map_mul' := (unitsHom hκ).map_mul

@[simp] theorem unitsEquiv_apply (κ : R ≃+* R') (hκ : σ.IsConjCompatible κ.toRingHom)
    (u : (R ⊗[k] A)ˣ) : σ.unitsEquiv κ hκ u = unitsHom hκ u := rfl

variable {d : ℕ} (b : Module.Basis (Fin d) k A)

/-- The induced isomorphism of points of the unit group scheme of `A`. -/
def pointsEquiv (κ : R ≃+* R') (hκ : σ.IsConjCompatible κ.toRingHom) :
    (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) R) ≃*
      (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) R') :=
  (affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) R)).trans
    ((σ.unitsEquiv κ hκ).trans (affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) R')).symm)

theorem affinePointsEquiv_pointsEquiv (κ : R ≃+* R') (hκ : σ.IsConjCompatible κ.toRingHom)
    (x : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) R)) :
    affinePointsEquiv b _ (σ.pointsEquiv b κ hκ x) =
      unitsHom hκ (affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) R) x) := by
  rw [pointsEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

/-- Composing the induced maps of mutually inverse coefficient maps gives the identity. -/
theorem pointsEquiv_pointsEquiv {κ : R ≃+* R'} (hκ : σ.IsConjCompatible κ.toRingHom)
    {κ' : R' ≃+* R} (hκ' : σ.IsConjCompatible κ'.toRingHom) (hinv : ∀ y, κ' (κ y) = y)
    (x : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) R)) :
    σ.pointsEquiv b κ' hκ' (σ.pointsEquiv b κ hκ x) = x := by
  apply (affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) R)).injective
  rw [affinePointsEquiv_pointsEquiv, affinePointsEquiv_pointsEquiv]
  exact unitsHom_unitsHom hκ hκ' hinv _

/-- Naturality of the induced point maps in compatible coefficient changes. -/
theorem affinePointMap_pointsEquiv {S S' : Type u} [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra k S'] {κ : R ≃+* R'} (hκ : σ.IsConjCompatible κ.toRingHom)
    {κS : S ≃+* S'} (hκS : σ.IsConjCompatible κS.toRingHom)
    (f : R →ₐ[k] S) (f' : R' →ₐ[k] S') (hcomm : ∀ y, f' (κ y) = κS (f y))
    (x : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) R)) :
    (groupScheme b).affinePointMap (CommAlgCat.ofHom f') (σ.pointsEquiv b κ hκ x) =
      σ.pointsEquiv b κS hκS ((groupScheme b).affinePointMap (CommAlgCat.ofHom f) x) := by
  apply (affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) S')).injective
  change affinePointsEquiv b _ ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f').op ≫ _) =
    affinePointsEquiv b _ (σ.pointsEquiv b κS hκS
      ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op ≫ x))
  rw [affinePointsEquiv_naturality, affinePointsEquiv_pointsEquiv, affinePointsEquiv_pointsEquiv,
    affinePointsEquiv_naturality]
  exact map_unitsHom hκ f f' hκS hcomm _

end Equiv

section Topology

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace R'] [IsTopologicalRing R']

omit [IsTopologicalRing R'] in
/-- With module topologies, the tensor map of a continuous compatible map is continuous. -/
theorem continuous_tensorMap {d : ℕ} (b : Module.Basis (Fin d) k A)
    [TopologicalSpace (R ⊗[k] A)] [IsModuleTopology R (R ⊗[k] A)]
    [TopologicalSpace (R' ⊗[k] A)] [IsModuleTopology R' (R' ⊗[k] A)]
    {κ : R →+* R'} (hκ : σ.IsConjCompatible κ) (hc : Continuous κ) :
    Continuous (σ.tensorMap κ hκ) := by
  have : ContinuousAdd (R' ⊗[k] A) := IsModuleTopology.toContinuousAdd R' _
  have : ContinuousSMul R' (R' ⊗[k] A) := IsModuleTopology.toContinuousSMul R' _
  have heq : (σ.tensorMap κ hκ : R ⊗[k] A → R' ⊗[k] A) = fun x =>
      ∑ i, κ ((b.baseChange R).repr x i) • ((1 : R') ⊗ₜ[k] σ (b i)) :=
    funext fun x => tensorMap_eq_sum hκ b x
  rw [heq]
  refine continuous_finsetSum _ fun i _ => ?_
  have hcoord : Continuous ((b.baseChange R).coord i : R ⊗[k] A → R) :=
    IsModuleTopology.continuous_of_linearMap (R := R) (A := R ⊗[k] A) (B := R)
      ((b.baseChange R).coord i)
  exact (hc.comp hcoord).smul
    (continuous_const : Continuous fun _ : R ⊗[k] A => ((1 : R') ⊗ₜ[k] σ (b i)))

variable {d : ℕ} (b : Module.Basis (Fin d) k A)

/-- The induced map of unit points is continuous for the affine point topologies. -/
theorem continuous_pointsEquiv (κ : R ≃+* R') (hκ : σ.IsConjCompatible κ.toRingHom)
    (hc : Continuous κ) :
    @Continuous _ _
      ((groupScheme b).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) R))
      ((groupScheme b).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) R'))
      (σ.pointsEquiv b κ hκ) := by
  let : TopologicalSpace (R ⊗[k] A) := moduleTopology R _
  have : IsModuleTopology R (R ⊗[k] A) := ⟨rfl⟩
  let : TopologicalSpace (R' ⊗[k] A) := moduleTopology R' _
  have : IsModuleTopology R' (R' ⊗[k] A) := ⟨rfl⟩
  let := (groupScheme b).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) R)
  let := (groupScheme b).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) R')
  have hΨ := σ.continuous_tensorMap b hκ hc
  have hu : Continuous (σ.unitsEquiv κ hκ) := by
    apply Units.continuous_iff.mpr
    constructor
    · exact hΨ.comp Units.continuous_coe_inv
    · exact hΨ.comp Units.continuous_val
  have h₁ := (affinePointsContinuousEquiv (R := R) b).continuous
  have h₂ := (affinePointsContinuousEquiv (R := R') b).symm.continuous
  exact h₂.comp (hu.comp h₁)

/-- The induced isomorphism of unit points as an isomorphism of topological groups. -/
def pointsContinuousEquiv (κ : R ≃+* R') (hκ : σ.IsConjCompatible κ.toRingHom)
    (hc : Continuous κ) (hc' : Continuous κ.symm) :
    letI := (groupScheme b).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) R)
    letI := (groupScheme b).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) R')
    (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) R) ≃ₜ*
      (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) R') :=
  letI := (groupScheme b).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) R)
  letI := (groupScheme b).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) R')
  { σ.pointsEquiv b κ hκ with
    continuous_toFun := σ.continuous_pointsEquiv b κ hκ hc
    continuous_invFun := by
      have h := σ.continuous_pointsEquiv b κ.symm (σ.isConjCompatible_symm hκ) hc'
      have heq : ((σ.pointsEquiv b κ hκ).symm : _ → _) =
          σ.pointsEquiv b κ.symm (σ.isConjCompatible_symm hκ) := by
        funext y
        apply (σ.pointsEquiv b κ hκ).injective
        rw [MulEquiv.apply_symm_apply]
        exact (pointsEquiv_pointsEquiv σ b (σ.isConjCompatible_symm hκ) hκ
          (fun z => κ.apply_symm_apply z) y).symm
      change Continuous (σ.pointsEquiv b κ hκ).symm
      rw [heq]
      exact h }

@[simp] theorem pointsContinuousEquiv_apply (κ : R ≃+* R') (hκ : σ.IsConjCompatible κ.toRingHom)
    (hc : Continuous κ) (hc' : Continuous κ.symm)
    (x : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) R)) :
    σ.pointsContinuousEquiv b κ hκ hc hc' x = σ.pointsEquiv b κ hκ x := rfl

end Topology

end SemilinearInvolution

end Langlands.GroupScheme.FiniteAlgebraUnits
