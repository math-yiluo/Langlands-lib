import Langlands.Covering.BrylinskiDeligne.CongruenceLattice
import Langlands.Covering.Dual.CorootScale
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! # The modified root datum of a covering -/

noncomputable section

open Function Module Set Submodule
open Langlands.Covering.BrylinskiDeligne

namespace Langlands.Covering.Dual

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable (P : RootDatum ι X Y) (Q : QuadraticForm ℤ Y) (n : ℕ)

section Lattice

theorem dvd_polarBilin_coroot_of_mem_congruenceLattice (i : ι)
    (y : congruenceLattice Q.polarBilin n) :
    (n : ℤ) ∣ Q.polarBilin (y : Y) (P.coroot i) :=
  (mem_congruenceLattice Q.polarBilin n).mp y.property _

theorem scaledCoroot_mem_congruenceLattice (hn : 0 < n) (i : ι)
    (hQ : ∀ y : Y, Q (P.coreflection i y) = Q y) :
    scaledCoroot P Q n i ∈ congruenceLattice Q.polarBilin n :=
  (mem_congruenceLattice Q.polarBilin n).mpr
    (degree_dvd_polarBilin_scaledCoroot P Q n (Int.natCast_pos.mpr hn) i hQ)

include P in
/-- The cocharacter module of a root datum with finitely generated cocharacters is free. -/
theorem free_of_rootDatum [Module.Finite ℤ Y] : Module.Free ℤ Y := by
  have : IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  infer_instance

include P in
/-- The congruence lattice of a root datum with finitely generated cocharacters is reflexive. -/
theorem isReflexive_congruenceLattice [Module.Finite ℤ Y] :
    IsReflexive ℤ (congruenceLattice Q.polarBilin n) := by
  have := free_of_rootDatum P
  infer_instance

include P in
/-- The integral dual of the congruence lattice is finitely generated. -/
theorem finite_dual_congruenceLattice [Module.Finite ℤ Y] :
    Module.Finite ℤ (Dual ℤ (congruenceLattice Q.polarBilin n)) := by
  have := free_of_rootDatum P
  infer_instance

include P in
/-- The integral dual of the congruence lattice is free. -/
theorem free_dual_congruenceLattice [Module.Finite ℤ Y] :
    Module.Free ℤ (Dual ℤ (congruenceLattice Q.polarBilin n)) := by
  have := free_of_rootDatum P
  infer_instance

include P in
/-- The congruence lattice of a root datum with finitely generated cocharacters is free. -/
theorem free_congruenceLattice [Module.Finite ℤ Y] :
    Module.Free ℤ (congruenceLattice Q.polarBilin n) := by
  have := free_of_rootDatum P
  infer_instance

end Lattice

variable (hn : 0 < n) (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)

/-- The divided root `αᵢ / nᵢ`, an integral functional on the congruence lattice. -/
def modifiedRoot (i : ι) : Dual ℤ (congruenceLattice Q.polarBilin n) :=
  dividedRoot P Q n (Int.natCast_pos.mpr hn) i (hQ i) _
    (dvd_polarBilin_coroot_of_mem_congruenceLattice P Q n i)

/-- The scaled coroot `nᵢ αᵢ∨`, an element of the congruence lattice. -/
def modifiedCoroot (i : ι) : congruenceLattice Q.polarBilin n :=
  ⟨scaledCoroot P Q n i, scaledCoroot_mem_congruenceLattice P Q n hn i (hQ i)⟩

@[simp] theorem coe_modifiedCoroot (i : ι) :
    (modifiedCoroot P Q n hn hQ i : Y) = corootScale P Q n i • P.coroot i :=
  rfl

theorem corootScale_mul_modifiedRoot_apply (i : ι) (y : congruenceLattice Q.polarBilin n) :
    corootScale P Q n i * modifiedRoot P Q n hn hQ i y = P.root' i (y : Y) :=
  mul_dividedRoot_apply P Q n _ i (hQ i) _ _ y

theorem modifiedRoot_modifiedCoroot_self (i : ι) :
    modifiedRoot P Q n hn hQ i (modifiedCoroot P Q n hn hQ i) = 2 :=
  dividedRoot_scaledCoroot P Q n _ i (hQ i) _ _ _

theorem corootScale_mul_modifiedRoot_modifiedCoroot (i j : ι) :
    corootScale P Q n i * modifiedRoot P Q n hn hQ i (modifiedCoroot P Q n hn hQ j) =
      corootScale P Q n j * P.pairing i j := by
  rw [corootScale_mul_modifiedRoot_apply, coe_modifiedCoroot, map_zsmul,
    RootPairing.root'_coroot_eq_pairing, smul_eq_mul]

include hn in
/-- Two indices whose rescaled pairings with the other coroot both equal two coincide in a finite
reduced root datum. -/
theorem eq_of_corootScale_mul_pairing [Finite ι] [P.IsReduced] {i j : ι}
    (hij : corootScale P Q n i * P.pairing j i = corootScale P Q n j * 2)
    (hji : corootScale P Q n j * P.pairing i j = corootScale P Q n i * 2) : i = j := by
  have : IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have hi := corootScale_pos P Q n (Int.natCast_pos.mpr hn) i
  have hj := corootScale_pos P Q n (Int.natCast_pos.mpr hn) j
  have hcox : P.coxeterWeight i j = 4 := by
    apply mul_left_cancel₀ (mul_pos hi hj).ne'
    rw [RootPairing.coxeterWeight]
    linear_combination (corootScale P Q n j * P.pairing i j) * hij +
      (2 * corootScale P Q n j) * hji
  have hdep := (P.coxeterWeight_eq_four_iff_not_linearIndependent).mp hcox
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) i j hdep with h | h
  · exact P.root.injective h
  · exfalso
    have hneg : P.pairing j i = -2 := by
      have h' : P.root j = -P.root i := by rw [h, neg_neg]
      rw [← RootPairing.root_coroot_eq_pairing, h', map_neg, LinearMap.neg_apply,
        RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same]
    rw [hneg] at hij
    nlinarith

theorem modifiedRoot_injective [Finite ι] [P.IsReduced] :
    Injective (modifiedRoot P Q n hn hQ) := by
  intro i j h
  apply eq_of_corootScale_mul_pairing P Q n hn
  · rw [← corootScale_mul_modifiedRoot_modifiedCoroot P Q n hn hQ j i, ← h,
      modifiedRoot_modifiedCoroot_self]
  · rw [← corootScale_mul_modifiedRoot_modifiedCoroot P Q n hn hQ i j, h,
      modifiedRoot_modifiedCoroot_self]

theorem modifiedCoroot_injective [Finite ι] [P.IsReduced] :
    Injective (modifiedCoroot P Q n hn hQ) := by
  intro i j h
  apply eq_of_corootScale_mul_pairing P Q n hn
  · rw [← corootScale_mul_modifiedRoot_modifiedCoroot P Q n hn hQ j i, h,
      modifiedRoot_modifiedCoroot_self]
  · rw [← corootScale_mul_modifiedRoot_modifiedCoroot P Q n hn hQ i j, ← h,
      modifiedRoot_modifiedCoroot_self]

include hn hQ in
/-- The modified root datum of Weissman's Construction 1.3: the cocharacter module is the
congruence lattice `Y_{Q,n}`, the character module is its integral dual, and at every original
root index the root is `αᵢ / nᵢ` and the coroot is `nᵢ αᵢ∨`. -/
def modifiedRootDatum [Finite ι] [P.IsReduced] [Module.Finite ℤ Y] :
    RootDatum ι (Dual ℤ (congruenceLattice Q.polarBilin n)) (congruenceLattice Q.polarBilin n) :=
  haveI := isReflexive_congruenceLattice P Q n
  { toLinearMap := LinearMap.id
    root := ⟨modifiedRoot P Q n hn hQ, modifiedRoot_injective P Q n hn hQ⟩
    coroot := ⟨modifiedCoroot P Q n hn hQ, modifiedCoroot_injective P Q n hn hQ⟩
    root_coroot_two := modifiedRoot_modifiedCoroot_self P Q n hn hQ
    reflectionPerm := P.reflectionPerm
    reflectionPerm_root := by
      intro i j
      ext y
      apply mul_left_cancel₀ (corootScale_pos P Q n (Int.natCast_pos.mpr hn) j).ne'
      have key := congrArg (fun x => P.toLinearMap x (y : Y)) (P.reflectionPerm_root i j)
      simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        RootPairing.root_coroot_eq_pairing] at key
      have h1 := corootScale_mul_modifiedRoot_apply P Q n hn hQ j y
      have h2 := corootScale_mul_modifiedRoot_apply P Q n hn hQ i y
      have h3 := corootScale_mul_modifiedRoot_modifiedCoroot P Q n hn hQ j i
      have h4 := corootScale_mul_modifiedRoot_apply P Q n hn hQ (P.reflectionPerm i j) y
      rw [corootScale_reflectionPerm P Q n i (hQ i) j] at h4
      change corootScale P Q n j *
          (modifiedRoot P Q n hn hQ j y - modifiedRoot P Q n hn hQ j
            (modifiedCoroot P Q n hn hQ i) * modifiedRoot P Q n hn hQ i y) =
        corootScale P Q n j * modifiedRoot P Q n hn hQ (P.reflectionPerm i j) y
      linear_combination h1 - (modifiedRoot P Q n hn hQ i y) * h3 - (P.pairing j i) * h2 - h4 +
        key
    reflectionPerm_coroot := by
      intro i j
      apply Subtype.ext
      change (modifiedCoroot P Q n hn hQ j : Y) - modifiedRoot P Q n hn hQ i
          (modifiedCoroot P Q n hn hQ j) • scaledCoroot P Q n i =
        scaledCoroot P Q n (P.reflectionPerm i j)
      rw [modifiedRoot, sub_dividedRoot_smul_scaledCoroot, coe_modifiedCoroot, map_zsmul,
        ← RootPairing.coroot_reflectionPerm, scaledCoroot,
        corootScale_reflectionPerm P Q n i (hQ i) j] }

variable [Finite ι] [P.IsReduced] [Module.Finite ℤ Y]

@[simp] theorem modifiedRootDatum_root (i : ι) :
    (modifiedRootDatum P Q n hn hQ).root i = modifiedRoot P Q n hn hQ i :=
  rfl

@[simp] theorem modifiedRootDatum_coroot (i : ι) :
    (modifiedRootDatum P Q n hn hQ).coroot i = modifiedCoroot P Q n hn hQ i :=
  rfl

@[simp] theorem modifiedRootDatum_reflectionPerm (i : ι) :
    (modifiedRootDatum P Q n hn hQ).reflectionPerm i = P.reflectionPerm i :=
  rfl

theorem modifiedRootDatum_toLinearMap_apply (f : Dual ℤ (congruenceLattice Q.polarBilin n))
    (y : congruenceLattice Q.polarBilin n) :
    (modifiedRootDatum P Q n hn hQ).toLinearMap f y = f y :=
  rfl

theorem modifiedRootDatum_pairing (i j : ι) :
    (modifiedRootDatum P Q n hn hQ).pairing i j =
      modifiedRoot P Q n hn hQ i (modifiedCoroot P Q n hn hQ j) :=
  rfl

/-- The Cartan entries of the modified datum: `nᵢ ⟨αᵢ/nᵢ, nⱼ αⱼ∨⟩ = nⱼ ⟨αᵢ, αⱼ∨⟩`. -/
theorem corootScale_mul_modifiedRootDatum_pairing (i j : ι) :
    corootScale P Q n i * (modifiedRootDatum P Q n hn hQ).pairing i j =
      corootScale P Q n j * P.pairing i j :=
  corootScale_mul_modifiedRoot_modifiedCoroot P Q n hn hQ i j

theorem modifiedRootDatum_coxeterWeight (i j : ι) :
    (modifiedRootDatum P Q n hn hQ).coxeterWeight i j = P.coxeterWeight i j := by
  have hi := corootScale_pos P Q n (Int.natCast_pos.mpr hn) i
  have hj := corootScale_pos P Q n (Int.natCast_pos.mpr hn) j
  apply mul_left_cancel₀ (mul_pos hi hj).ne'
  have h1 := corootScale_mul_modifiedRootDatum_pairing P Q n hn hQ i j
  have h2 := corootScale_mul_modifiedRootDatum_pairing P Q n hn hQ j i
  rw [RootPairing.coxeterWeight, RootPairing.coxeterWeight]
  linear_combination
    (corootScale P Q n j * (modifiedRootDatum P Q n hn hQ).pairing j i) * h1 +
      (corootScale P Q n j * P.pairing i j) * h2

instance modifiedRootDatum_isReduced : (modifiedRootDatum P Q n hn hQ).IsReduced := by
  have := isReflexive_congruenceLattice P Q n
  have := free_of_rootDatum P
  have : IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  refine ⟨fun i j h => ?_⟩
  rw [← RootPairing.coxeterWeight_eq_four_iff_not_linearIndependent,
    modifiedRootDatum_coxeterWeight, RootPairing.coxeterWeight_eq_four_iff_not_linearIndependent]
    at h
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) i j h with h' | h'
  · exact Or.inl (by rw [P.root.injective h'])
  · right
    have hj : j = P.reflectionPerm i i := P.root.injective <| by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, h', neg_neg]
    subst hj
    rw [← modifiedRootDatum_reflectionPerm P Q n hn hQ, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, neg_neg]

section Base

variable (b : P.Base)

private theorem linearIndepOn_smul {R M κ : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] {v : κ → M} {s : Set κ} (hv : LinearIndepOn R v s) {c : κ → R}
    (hc : ∀ i ∈ s, c i ≠ 0) : LinearIndepOn R (fun i => c i • v i) s := by
  rw [LinearIndepOn, linearIndependent_iff'] at hv ⊢
  intro t g hg i hi
  have := hv t (fun j => g j * c j) (by simpa [mul_smul] using hg) i hi
  exact (mul_eq_zero.mp this).resolve_right (hc i i.2)

theorem modifiedRootDatum_linearIndepOn_coroot :
    LinearIndepOn ℤ (modifiedRootDatum P Q n hn hQ).coroot b.support := by
  apply LinearIndepOn.of_comp (congruenceLattice Q.polarBilin n).subtype
  exact linearIndepOn_smul b.linearIndepOn_coroot fun i _ =>
    (corootScale_pos P Q n (Int.natCast_pos.mpr hn) i).ne'

theorem modifiedRootDatum_linearIndepOn_root :
    LinearIndepOn ℤ (modifiedRootDatum P Q n hn hQ).root b.support := by
  have := Fintype.ofFinite ι
  exact (modifiedRootDatum P Q n hn hQ).linearIndepOn_coroot_iff.mp
    (modifiedRootDatum_linearIndepOn_coroot P Q n hn hQ b)

theorem modifiedRootDatum_pairingIn_eq (i j : ι) :
    (modifiedRootDatum P Q n hn hQ).pairingIn ℤ i j = (modifiedRootDatum P Q n hn hQ).pairing i j :=
  (modifiedRootDatum P Q n hn hQ).algebraMap_pairingIn ℤ i j

theorem modifiedRootDatum_pairingIn_nonpos :
    Set.Pairwise (b.support : Set ι)
      fun i j => (modifiedRootDatum P Q n hn hQ).pairingIn ℤ i j ≤ 0 := by
  intro i hi j hj hij
  have hle : P.pairing i j ≤ 0 := by
    have := b.pairingIn_le_zero_of_ne hij hi hj
    rwa [show P.pairingIn ℤ i j = P.pairing i j from P.algebraMap_pairingIn ℤ i j] at this
  have hni := corootScale_pos P Q n (Int.natCast_pos.mpr hn) i
  have hnj := corootScale_pos P Q n (Int.natCast_pos.mpr hn) j
  have h := corootScale_mul_modifiedRootDatum_pairing P Q n hn hQ i j
  rw [modifiedRootDatum_pairingIn_eq]
  nlinarith

theorem modifiedRootDatum_root_mem_span (i : ι) :
    (modifiedRootDatum P Q n hn hQ).root i ∈
      span ℤ ((modifiedRootDatum P Q n hn hQ).root '' b.support) := by
  refine b.induction_reflect (p := fun i => (modifiedRootDatum P Q n hn hQ).root i ∈
    span ℤ ((modifiedRootDatum P Q n hn hQ).root '' b.support)) i ?_ ?_ ?_
  · intro j hj
    rw [← modifiedRootDatum_reflectionPerm P Q n hn hQ, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
    exact neg_mem hj
  · intro j hj
    exact subset_span (mem_image_of_mem _ hj)
  · intro j k hj hk
    rw [← modifiedRootDatum_reflectionPerm P Q n hn hQ, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_root]
    exact sub_mem hj (smul_mem _ _ (subset_span (mem_image_of_mem _ hk)))

theorem modifiedRootDatum_coroot_mem_span (i : ι) :
    (modifiedRootDatum P Q n hn hQ).coroot i ∈
      span ℤ ((modifiedRootDatum P Q n hn hQ).coroot '' b.support) := by
  refine b.induction_reflect (p := fun i => (modifiedRootDatum P Q n hn hQ).coroot i ∈
    span ℤ ((modifiedRootDatum P Q n hn hQ).coroot '' b.support)) i ?_ ?_ ?_
  · intro j hj
    rw [← modifiedRootDatum_reflectionPerm P Q n hn hQ, RootPairing.coroot_reflectionPerm,
      RootPairing.coreflection_apply_self]
    exact neg_mem hj
  · intro j hj
    exact subset_span (mem_image_of_mem _ hj)
  · intro j k hj hk
    rw [← modifiedRootDatum_reflectionPerm P Q n hn hQ, RootPairing.coroot_reflectionPerm,
      RootPairing.coreflection_apply_coroot]
    exact sub_mem hj (smul_mem _ _ (subset_span (mem_image_of_mem _ hk)))

/-- The base of the modified root datum induced by a base of the original datum: its simple roots
are `αᵢ / nᵢ` and its simple coroots are `nᵢ αᵢ∨` for the same simple indices. -/
def modifiedBase : (modifiedRootDatum P Q n hn hQ).Base :=
  let b' := RootPairing.Base.mkOfPairwiseLEZero (modifiedRootDatum P Q n hn hQ)
    (modifiedRootDatum_linearIndepOn_root P Q n hn hQ b)
    (modifiedRootDatum_pairingIn_nonpos P Q n hn hQ b)
    (modifiedRootDatum_coroot_mem_span P Q n hn hQ b)
    (modifiedRootDatum_root_mem_span P Q n hn hQ b)
  { support := b.support
    linearIndepOn_root := modifiedRootDatum_linearIndepOn_root P Q n hn hQ b
    linearIndepOn_coroot := modifiedRootDatum_linearIndepOn_coroot P Q n hn hQ b
    root_mem_or_neg_mem := fun i => by
      have := b'.root_mem_or_neg_mem i
      rwa [RootPairing.Base.mkOfPairwiseLEZero_support] at this
    coroot_mem_or_neg_mem := fun i => by
      have := b'.coroot_mem_or_neg_mem i
      rwa [RootPairing.Base.mkOfPairwiseLEZero_support] at this }

@[simp] theorem modifiedBase_support :
    (modifiedBase P Q n hn hQ b).support = b.support :=
  rfl

/-- The Cartan matrices of the original and induced bases satisfy
`nᵢ Ãᵢⱼ = nⱼ Aᵢⱼ`. -/
theorem corootScale_mul_modifiedBase_cartanMatrix (i j : b.support) :
    corootScale P Q n i * (modifiedBase P Q n hn hQ b).cartanMatrix i j =
      corootScale P Q n j * b.cartanMatrix i j := by
  change corootScale P Q n i * (modifiedRootDatum P Q n hn hQ).pairingIn ℤ i j =
    corootScale P Q n j * P.pairingIn ℤ i j
  rw [modifiedRootDatum_pairingIn_eq,
    show P.pairingIn ℤ i j = P.pairing i j from P.algebraMap_pairingIn ℤ i j]
  exact corootScale_mul_modifiedRootDatum_pairing P Q n hn hQ i j

end Base

end Langlands.Covering.Dual
