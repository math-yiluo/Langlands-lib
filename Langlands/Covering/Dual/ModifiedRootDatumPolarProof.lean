import Langlands.Covering.Dual.CoverDualInstances

/-! # The polar criterion for the modified root datum

This module proves `Langlands.Covering.Dual.ModifiedRootDatumPolarStatement`
(`modifiedRootDatumPolar`). Let `P : RootDatum ι X Y`, let `Q` be a Weyl-invariant quadratic
form on `Y` with polarization `B_Q`, and let `n > 0`. Suppose every `x ∈ X` has exactly one
`y ∈ Y` with `B_Q(y, z) = n ⟨x, z⟩` for all `z`, and every `Q(αᵢ∨)` is positive and divides
`n`. Then:

* `x ↦ y` is a linear map `polarMap : X → Y` (additivity by uniqueness), with values in the
  congruence lattice `Y_{Q,n}`, and a linear equivalence `polarLatticeEquiv : X ≃ Y_{Q,n}`:
  injective because `n ≠ 0` and the pairing of `P` is perfect, surjective because
  `z ↦ B_Q(y, z) / n` is an integral functional on `Y` for `y ∈ Y_{Q,n}`;
* `nᵢ Q(αᵢ∨) = n` (`corootScale_mul_coroot_value`), so the polarization identity
  `B_Q(αᵢ∨, z) = Q(αᵢ∨) ⟨αᵢ, z⟩` gives `polarMap αᵢ = nᵢ αᵢ∨` (`polarMap_root`) and
  `(αᵢ / nᵢ)(polarMap x) = ⟨x, αᵢ∨⟩` (`modifiedRoot_polarLatticeMap`);
* the transpose `polarWeightEquiv : Dual ℤ Y_{Q,n} ≃ Y` of `polarLatticeEquiv` through the
  perfect pairing of `P` is the weight map of the equivalence `polarEquiv` from the modified
  root datum to `P.flip`, which is the identity on indices.
-/

noncomputable section

universe u

open Module
open Langlands.Covering.BrylinskiDeligne

namespace Langlands.Covering.Dual.ModifiedRootDatumPolar

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable (P : RootDatum ι X Y) (Q : QuadraticForm ℤ Y) (n : ℕ)
variable (hpol : ∀ x : X, ∃! y : Y, ∀ z : Y, Q.polarBilin y z = (n : ℤ) * P.toLinearMap x z)

/-- The map `X → Y` sending `x` to the unique `y` with `B_Q(y, -) = n ⟨x, -⟩`; it is additive by
the uniqueness. -/
def polarMap : X →ₗ[ℤ] Y where
  toFun x := (hpol x).exists.choose
  map_add' x x' := by
    refine (hpol (x + x')).unique (hpol (x + x')).exists.choose_spec ?_
    intro z
    rw [map_add, LinearMap.add_apply, (hpol x).exists.choose_spec z,
      (hpol x').exists.choose_spec z, map_add, LinearMap.add_apply, mul_add]
  map_smul' a x := by
    refine (hpol (a • x)).unique (hpol (a • x)).exists.choose_spec ?_
    intro z
    rw [RingHom.id_apply, map_smul, LinearMap.smul_apply, (hpol x).exists.choose_spec z,
      map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem polarBilin_polarMap (x : X) (z : Y) :
    Q.polarBilin (polarMap P Q n hpol x) z = (n : ℤ) * P.toLinearMap x z :=
  (hpol x).exists.choose_spec z

theorem polarMap_eq_iff (x : X) (y : Y) :
    polarMap P Q n hpol x = y ↔ ∀ z : Y, Q.polarBilin y z = (n : ℤ) * P.toLinearMap x z := by
  constructor
  · rintro rfl
    exact polarBilin_polarMap P Q n hpol x
  · intro hy
    exact (hpol x).unique (polarBilin_polarMap P Q n hpol x) hy

theorem polarMap_mem_congruenceLattice (x : X) :
    polarMap P Q n hpol x ∈ congruenceLattice Q.polarBilin n := by
  intro z
  rw [polarBilin_polarMap]
  exact dvd_mul_right _ _

/-- The polar map with values in the congruence lattice `Y_{Q,n}`. -/
def polarLatticeMap : X →ₗ[ℤ] congruenceLattice Q.polarBilin n :=
  (polarMap P Q n hpol).codRestrict _ (polarMap_mem_congruenceLattice P Q n hpol)

@[simp] theorem coe_polarLatticeMap (x : X) :
    (polarLatticeMap P Q n hpol x : Y) = polarMap P Q n hpol x :=
  rfl

theorem polarLatticeMap_injective (hn : 0 < n) :
    Function.Injective (polarLatticeMap P Q n hpol) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 : polarMap P Q n hpol x = 0 := by
    simpa using congrArg Subtype.val hx
  apply (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
  rw [map_zero]
  ext z
  have := polarBilin_polarMap P Q n hpol x z
  rw [h0, map_zero, LinearMap.zero_apply] at this
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa [hn', hn.ne'] using this.symm

/-- The functional `z ↦ B_Q(y, z) / n` on `Y` for `y` in the congruence lattice. -/
def quotientFunctional (y : congruenceLattice Q.polarBilin n) : Dual ℤ Y where
  toFun z := Q.polarBilin (y : Y) z / n
  map_add' z z' := by
    rw [map_add, Int.add_ediv_of_dvd_left (y.property z)]
  map_smul' a z := by
    rw [map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul,
      Int.mul_ediv_assoc _ (y.property z)]

theorem mul_quotientFunctional (y : congruenceLattice Q.polarBilin n) (z : Y) :
    (n : ℤ) * quotientFunctional Q n y z = Q.polarBilin (y : Y) z :=
  Int.mul_ediv_cancel' (y.property z)

theorem polarLatticeMap_surjective : Function.Surjective (polarLatticeMap P Q n hpol) := by
  intro y
  refine ⟨P.toPerfPair.symm (quotientFunctional Q n y), Subtype.ext ?_⟩
  rw [coe_polarLatticeMap, polarMap_eq_iff]
  intro z
  rw [LinearMap.apply_symm_toPerfPair_self, mul_quotientFunctional]

/-- The polar map as a linear equivalence `X ≃ Y_{Q,n}`. -/
def polarLatticeEquiv (hn : 0 < n) : X ≃ₗ[ℤ] congruenceLattice Q.polarBilin n :=
  LinearEquiv.ofBijective (polarLatticeMap P Q n hpol)
    ⟨polarLatticeMap_injective P Q n hpol hn, polarLatticeMap_surjective P Q n hpol⟩

@[simp] theorem polarLatticeEquiv_apply (hn : 0 < n) (x : X) :
    polarLatticeEquiv P Q n hpol hn x = polarLatticeMap P Q n hpol x :=
  rfl

/-- When `0 < Q(αᵢ∨)` divides `n`, the coroot scale `nᵢ` is `n / Q(αᵢ∨)`. -/
theorem corootScale_mul_coroot_value (i : ι) (hi : 0 < Q (P.coroot i) ∧ Q (P.coroot i) ∣ (n : ℤ)) :
    corootScale P Q n i * Q (P.coroot i) = n := by
  rw [corootScale, Int.gcd_eq_right hi.1.le hi.2]
  exact Int.ediv_mul_cancel hi.2

theorem polarMap_root (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)
    (hdiv : ∀ i : ι, 0 < Q (P.coroot i) ∧ Q (P.coroot i) ∣ (n : ℤ)) (i : ι) :
    polarMap P Q n hpol (P.root i) = corootScale P Q n i • P.coroot i := by
  rw [polarMap_eq_iff]
  intro z
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, polarBilin_coroot P Q i (hQ i),
    ← mul_assoc, corootScale_mul_coroot_value P Q n i (hdiv i)]

theorem modifiedRoot_polarLatticeMap (hn : 0 < n)
    (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)
    (hdiv : ∀ i : ι, 0 < Q (P.coroot i) ∧ Q (P.coroot i) ∣ (n : ℤ)) (i : ι) (x : X) :
    modifiedRoot P Q n hn hQ i (polarLatticeMap P Q n hpol x) = P.toLinearMap x (P.coroot i) := by
  have h1 := corootScale_mul_modifiedRoot_apply P Q n hn hQ i (polarLatticeMap P Q n hpol x)
  have h2 := polarBilin_coroot P Q i (hQ i) (polarMap P Q n hpol x)
  have h3 := polarBilin_polarMap P Q n hpol x (P.coroot i)
  have hsym : Q.polarBilin (P.coroot i) (polarMap P Q n hpol x) =
      Q.polarBilin (polarMap P Q n hpol x) (P.coroot i) := by
    simpa only [QuadraticMap.polarBilin_apply_apply] using
      QuadraticMap.polar_comm Q (P.coroot i) (polarMap P Q n hpol x)
  have h4 := corootScale_mul_coroot_value P Q n i (hdiv i)
  rw [coe_polarLatticeMap] at h1
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  apply mul_left_cancel₀ hn'.ne'
  linear_combination (-(modifiedRoot P Q n hn hQ i (polarLatticeMap P Q n hpol x))) * h4 +
    Q (P.coroot i) * h1 - h2 + hsym + h3

/-- The weight map `Dual ℤ Y_{Q,n} → Y`, the transpose of the polar equivalence through the
perfect pairing of `P`: it sends `g` to the `y ∈ Y` with `⟨x, y⟩ = g (polarMap x)` for all
`x ∈ X`. -/
def polarWeightEquiv (hn : 0 < n) : Dual ℤ (congruenceLattice Q.polarBilin n) ≃ₗ[ℤ] Y :=
  (polarLatticeEquiv P Q n hpol hn).dualMap.trans P.flip.toPerfPair.symm

theorem toLinearMap_polarWeightEquiv (hn : 0 < n)
    (g : Dual ℤ (congruenceLattice Q.polarBilin n)) (x : X) :
    P.toLinearMap x (polarWeightEquiv P Q n hpol hn g) = g (polarLatticeMap P Q n hpol x) := by
  simp [polarWeightEquiv]

variable [Finite ι] [P.IsReduced] [Module.Finite ℤ Y]

/-- The equivalence of the modified root datum with the dual datum `P.flip`: identity on indices,
coweight map the polar equivalence `X ≃ Y_{Q,n}` and weight map its transpose. -/
def polarEquiv (hn : 0 < n) (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)
    (hdiv : ∀ i : ι, 0 < Q (P.coroot i) ∧ Q (P.coroot i) ∣ (n : ℤ)) :
    RootPairing.Equiv (modifiedRootDatum P Q n hn hQ) P.flip where
  weightMap := polarWeightEquiv P Q n hpol hn
  coweightMap := polarLatticeEquiv P Q n hpol hn
  indexEquiv := Equiv.refl ι
  weight_coweight_transpose := by
    ext x g
    change P.toLinearMap x (polarWeightEquiv P Q n hpol hn g) = g (polarLatticeMap P Q n hpol x)
    exact toLinearMap_polarWeightEquiv P Q n hpol hn g x
  root_weightMap := by
    funext i
    change polarWeightEquiv P Q n hpol hn (modifiedRoot P Q n hn hQ i) = P.coroot i
    apply (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective
    ext x
    change P.toLinearMap x (polarWeightEquiv P Q n hpol hn (modifiedRoot P Q n hn hQ i)) =
      P.toLinearMap x (P.coroot i)
    rw [toLinearMap_polarWeightEquiv, modifiedRoot_polarLatticeMap P Q n hpol hn hQ hdiv]
  coroot_coweightMap := by
    funext i
    apply Subtype.ext
    change polarMap P Q n hpol (P.root i) = corootScale P Q n i • P.coroot i
    exact polarMap_root P Q n hpol hQ hdiv i
  bijective_weightMap := (polarWeightEquiv P Q n hpol hn).bijective
  bijective_coweightMap := (polarLatticeEquiv P Q n hpol hn).bijective

end Langlands.Covering.Dual.ModifiedRootDatumPolar

namespace Langlands.Covering.Dual

open ModifiedRootDatumPolar in
/-- The polar criterion: when `B_Q / n` identifies `X` with `Y_{Q,n}` and every `Q(αᵢ∨)` is
positive and divides `n`, the modified root datum is equivalent to the dual datum `P.flip`. -/
theorem modifiedRootDatumPolar : ModifiedRootDatumPolarStatement.{u} := by
  intro ι X Y _ _ _ _ P _ Q n hn hQ hpol hdiv
  exact ⟨polarEquiv P Q n hpol hn hQ hdiv, fun _ => rfl,
    fun x z => polarBilin_polarMap P Q n hpol x z⟩

end Langlands.Covering.Dual
