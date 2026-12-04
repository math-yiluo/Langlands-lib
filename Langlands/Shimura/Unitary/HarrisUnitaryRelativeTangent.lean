import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair
import Langlands.Representation.Archimedean.WignerLemma
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.NoncommRing

/-!
# The tangent quotient of the Harris unitary pair

For the pair `(𝔤, K₀,∞)` of `HarrisUnitaryArchimedeanPair`, with `𝔤 = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` and
`J = signatureMatrix n (n - 1)` at the distinguished index `d`, this file proves:

* `harrisUnitaryRelativeTangentEquiv`: `𝔤 / 𝔨` is isomorphic to the space
  `harrisUnitaryOffDiagonal n` of matrices `Y` with `Y J + J Y = 0`, by `X ↦ X_d J - J X_d`;
* `harrisUnitaryRelativeTangent_mk_ad_eq`: an element of `K₀,∞` whose component at `d` is the
  identity acts trivially on `𝔤 / 𝔨`;
* `harrisUnitaryCochain_apply_fixed_of_distinguished_one`: every value of a cochain of
  `(𝔤, K₀,∞)` is fixed by such elements;
* `subsingleton_harrisUnitaryCohomology_of_no_compact_invariants`: if no nonzero vector of the
  coefficient module is fixed by all such elements, every relative cohomology group is zero.

See `HarrisUnitaryRelativeTangent.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

open HarrisUnitaryLieAlgebra Langlands.Archimedean

variable (n : ℕ) (I : Type*) [DecidableEq I] (d : I)


/-- The off-diagonal matrix directions for the Cartan decomposition at the
distinguished real factor. -/
def harrisUnitaryOffDiagonal : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.ker (LinearMap.mulRight ℂ (signatureMatrix n (n - 1)) + LinearMap.mulLeft ℂ (signatureMatrix n (n - 1)))

private def distinguishedMatrix : (HarrisUnitaryLieAlgebra n I) →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ) where
  toFun x := x.matrices d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The commutator with the signature matrix at the distinguished factor
lands in the off-diagonal space. -/
def harrisUnitaryTangentProjection : (HarrisUnitaryLieAlgebra n I) →ₗ[ℂ] harrisUnitaryOffDiagonal n :=
  ((LinearMap.mulRight ℂ (signatureMatrix n (n - 1)) - LinearMap.mulLeft ℂ (signatureMatrix n (n - 1))).comp
    (distinguishedMatrix n I d)).codRestrict _ fun x => by
  change (x.matrices d * (signatureMatrix n (n - 1)) - (signatureMatrix n (n - 1)) * x.matrices d) * (signatureMatrix n (n - 1)) +
    (signatureMatrix n (n - 1)) * (x.matrices d * (signatureMatrix n (n - 1)) - (signatureMatrix n (n - 1)) * x.matrices d) = 0
  calc
    _ = x.matrices d * ((signatureMatrix n (n - 1)) * (signatureMatrix n (n - 1))) - ((signatureMatrix n (n - 1)) * (signatureMatrix n (n - 1))) * x.matrices d := by noncomm_ring
    _ = _ := by rw [signatureMatrix_sq, mul_one, one_mul, sub_self]

omit [DecidableEq I] in
@[simp] theorem harrisUnitaryTangentProjection_val (x : (HarrisUnitaryLieAlgebra n I)) :
    (harrisUnitaryTangentProjection n I d x).val =
      x.matrices d * (signatureMatrix n (n - 1)) - (signatureMatrix n (n - 1)) * x.matrices d := rfl

omit [DecidableEq I] in
private theorem ker_harrisUnitaryTangentProjection :
    LinearMap.ker (harrisUnitaryTangentProjection n I d) = ((harrisUnitaryKAlgebra n I d).toSubmodule) := by
  ext x
  rw [LinearMap.mem_ker, LieSubalgebra.mem_toSubmodule, mem_harrisUnitaryKAlgebra]
  change harrisUnitaryTangentProjection n I d x = 0 ↔
    x.matrices d * (signatureMatrix n (n - 1)) = (signatureMatrix n (n - 1)) * x.matrices d
  rw [← Subtype.val_inj]
  exact sub_eq_zero

private theorem harrisUnitaryTangentProjection_surjective :
    Function.Surjective (harrisUnitaryTangentProjection n I d) := by
  intro y
  have hy : y.val * (signatureMatrix n (n - 1)) + (signatureMatrix n (n - 1)) * y.val = 0 := y.2
  have hj : (signatureMatrix n (n - 1)) * (y.val * (signatureMatrix n (n - 1))) = -y.val := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_right hy, neg_mul, mul_assoc, signatureMatrix_sq, mul_one]
  refine ⟨HarrisUnitaryLieAlgebra.mk (Pi.single d ((1 / 2 : ℂ) • (y.val * (signatureMatrix n (n - 1))))), Subtype.ext ?_⟩
  rw [harrisUnitaryTangentProjection_val, matrices_mk, Pi.single_eq_same, Matrix.smul_mul,
    Matrix.mul_smul, mul_assoc y.val, signatureMatrix_sq, mul_one, hj, ← smul_sub,
    sub_neg_eq_add, ← two_smul ℂ y.val, smul_smul]
  norm_num

/-- The relative tangent quotient of the full unitary pair is the off-diagonal
matrix space at its distinguished factor. -/
def harrisUnitaryRelativeTangentEquiv : ((HarrisUnitaryLieAlgebra n I) ⧸ ((harrisUnitaryKAlgebra n I d).toSubmodule)) ≃ₗ[ℂ] harrisUnitaryOffDiagonal n :=
  (Submodule.quotEquivOfEq _ _ (ker_harrisUnitaryTangentProjection n I d).symm).trans
    ((harrisUnitaryTangentProjection n I d).quotKerEquivOfSurjective
      (harrisUnitaryTangentProjection_surjective n I d))

@[simp] theorem harrisUnitaryRelativeTangentEquiv_mk (x : (HarrisUnitaryLieAlgebra n I)) :
    harrisUnitaryRelativeTangentEquiv n I d (Submodule.Quotient.mk x) =
      harrisUnitaryTangentProjection n I d x := by
  simp only [harrisUnitaryRelativeTangentEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The real compact factors away from the distinguished place act trivially
on the relative tangent directions. -/
theorem harrisUnitaryRelativeTangent_mk_ad_eq (k : harrisUnitaryK n I d)
    (hk : (harrisUnitaryLieUnit n I d k.val).val.matrices d = 1) (x : (HarrisUnitaryLieAlgebra n I)) :
    (Submodule.Quotient.mk (harrisUnitaryAd n I d k.val x) : (HarrisUnitaryLieAlgebra n I) ⧸ ((harrisUnitaryKAlgebra n I d).toSubmodule)) =
      Submodule.Quotient.mk x := by
  let g := harrisUnitaryLieUnit n I d k.val
  have hki : (g⁻¹ : (HarrisUnitaryLieAlgebra n I)ˣ).val.matrices d = 1 := by
    have h := congrArg (fun x : (HarrisUnitaryLieAlgebra n I) => x.matrices d) g.val_inv
    change (g.val.matrices d) * (g⁻¹ : (HarrisUnitaryLieAlgebra n I)ˣ).val.matrices d = 1 at h
    rw [show g.val.matrices d = 1 from hk, one_mul] at h
    exact h
  apply (harrisUnitaryRelativeTangentEquiv n I d).injective
  simp only [harrisUnitaryRelativeTangentEquiv_mk]
  apply Subtype.ext
  rw [harrisUnitaryTangentProjection_val, harrisUnitaryTangentProjection_val]
  have ha : (harrisUnitaryAd n I d k.val x).matrices d = x.matrices d := by
    rw [harrisUnitaryAd_apply, matrices_mul, matrices_mul, Pi.mul_apply, Pi.mul_apply, hk, hki,
      one_mul, mul_one]
  rw [ha]

section Cochains

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (harrisUnitaryK n I d) V)
  (π : (HarrisUnitaryLieAlgebra n I) →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}

omit [DecidableEq I] in
private theorem alternating_apply_eq_of_horizontal
    (f : (HarrisUnitaryLieAlgebra n I) [⋀^Fin q]→ₗ[ℂ] V)
    (hf : ∀ (x : Fin q → (HarrisUnitaryLieAlgebra n I)) (i : Fin q), x i ∈ harrisUnitaryKAlgebra n I d → f x = 0)
    (x y : Fin q → (HarrisUnitaryLieAlgebra n I)) (hxy : ∀ i, y i - x i ∈ harrisUnitaryKAlgebra n I d) :
    f y = f x := by
  have h : ∀ s : Finset (Fin q), f (s.piecewise y x) = f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.piecewise_insert, ← sub_add_cancel (y i) (x i), AlternatingMap.map_update_add]
      have hxi : (s.piecewise y x) i = x i := Finset.piecewise_eq_of_notMem _ _ _ hi
      rw [hf _ i (by rw [Function.update_self]; exact hxy i), zero_add,
        ← hxi, Function.update_eq_self, ih]
  simpa using h Finset.univ

/-- Every value of a relative cochain is fixed by the compact factors away from the
distinguished real place. -/
theorem harrisUnitaryCochain_apply_fixed_of_distinguished_one
    {f : (HarrisUnitaryLieAlgebra n I) [⋀^Fin q]→ₗ[ℂ] V} (hf : f ∈ (harrisUnitaryPair n I d).cochains ρ π q)
    (k : harrisUnitaryK n I d)
    (hk : (harrisUnitaryLieUnit n I d k.val).val.matrices d = 1) (x : Fin q → (HarrisUnitaryLieAlgebra n I)) :
    ρ k (f x) = f x := by
  let P := harrisUnitaryPair n I d
  have hfRel : f ∈ relativeCochains π (harrisUnitaryKAlgebra n I d) q :=
    (Submodule.mem_inf.mp hf).1
  have hfK : f ∈ P.equivariantCochains ρ q := (Submodule.mem_inf.mp hf).2
  rw [mem_relativeCochains_iff] at hfRel
  have hdiff (i : Fin q) : P.ad k (x i) - x i ∈ harrisUnitaryKAlgebra n I d :=
    (Submodule.Quotient.eq ((harrisUnitaryKAlgebra n I d).toSubmodule)).mp (harrisUnitaryRelativeTangent_mk_ad_eq n I d k hk (x i))
  calc
    ρ k (f x) = f (fun i => P.ad k (x i)) := (hfK k x).symm
    _ = f x := alternating_apply_eq_of_horizontal n I d f hfRel.1 x _ hdiff

/-- Without invariant coefficient vectors for the other real compact factors, the
relative cohomology is zero. -/
theorem subsingleton_harrisUnitaryCohomology_of_no_compact_invariants
    (h : ∀ v : V, (∀ k : harrisUnitaryK n I d,
      (harrisUnitaryLieUnit n I d k.val).val.matrices d = 1 → ρ k v = v) → v = 0) :
    Subsingleton ((harrisUnitaryPair n I d).cohomology ρ π q) := by
  let P := harrisUnitaryPair n I d
  have hz (z : P.cocycles ρ π q) : (z : (HarrisUnitaryLieAlgebra n I) [⋀^Fin q]→ₗ[ℂ] V) = 0 := by
    ext x
    exact h (z.val x) fun k hk =>
      harrisUnitaryCochain_apply_fixed_of_distinguished_one n I d ρ π
        (Submodule.mem_inf.mp z.property).1 k hk x
  have : Subsingleton (P.cocycles ρ π q) :=
    ⟨fun z w => Subtype.ext ((hz z).trans (hz w).symm)⟩
  exact (Submodule.mkQ_surjective _).subsingleton

end Cochains

end Langlands.Shimura
