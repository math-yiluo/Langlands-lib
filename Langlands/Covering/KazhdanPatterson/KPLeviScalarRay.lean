import Langlands.Covering.KazhdanPatterson.KPLeviChamberDescent
import Langlands.BaseChange.LeviNormDescent
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Separating Levi blocks by a central perturbation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape scalar)
open Filter _root_.Topology _root_.Polynomial

variable {r n : ℕ} {F : Type} [Field F] (B : BlockShape r)

/-- The linear operator on the space of rectangular matrices between two blocks. -/
def blockAction {a b : ℕ} (x : GeneralLinear a F) (y : GeneralLinear b F) :
    Module.End F (Matrix (Fin a) (Fin b) F) where
  toFun X := x.val * X * (y⁻¹).val
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

private theorem blockAction_eigen {a b : ℕ} (x : GeneralLinear a F) (y : GeneralLinear b F)
    (u v : Fˣ) {M : Matrix (Fin a) (Fin b) F} (hM : M ≠ 0)
    (h : (scalar u * x).val * M = M * (scalar v * y).val) :
    (blockAction x y).HasEigenvalue (u.val⁻¹ * v.val) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨?_, hM⟩)
  have hs {d : ℕ} (w : Fˣ) (z : GeneralLinear d F) : (scalar w * z).val = w.val • z.val := by
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  rw [hs, hs, Matrix.smul_mul, Matrix.mul_smul] at h
  rw [Module.End.mem_eigenspace_iff]
  change x.val * M * (y⁻¹).val = _
  have he := congrArg (fun N => u.val⁻¹ • N) h
  rw [inv_smul_smul₀ u.ne_zero, smul_smul] at he
  rw [he, Matrix.smul_mul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

private theorem offBlock_intertwines (m : B.Levi F) (g : GeneralLinear r F)
    (h : Commute (B.leviEmbedding F m) g) (i j : Fin B.length) :
    (m i).val * g.val.submatrix (B.index i) (B.index j) =
      g.val.submatrix (B.index i) (B.index j) * (m j).val := by
  ext a b
  have he : (∑ k : Fin r, B.leviEmbedding F m (B.index i a) k * g k (B.index j b)) =
      ∑ k : Fin r, g (B.index i a) k * B.leviEmbedding F m k (B.index j b) :=
    congrArg (fun z : GeneralLinear r F => z (B.index i a) (B.index j b)) h.eq
  rw [← Equiv.sum_comp B.indexEquiv, ← Equiv.sum_comp B.indexEquiv] at he
  simp only [← Finset.univ_sigma_univ, Finset.sum_sigma] at he
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j] at he
  · change (∑ t : Fin (B.size i), B.leviEmbedding F m (B.index i a) (B.index i t) *
        g (B.index i t) (B.index j b)) = ∑ t : Fin (B.size j),
        g (B.index i a) (B.index j t) * B.leviEmbedding F m (B.index j t) (B.index j b) at he
    simpa only [BlockShape.leviEmbedding_apply_same, Matrix.mul_apply, Matrix.submatrix_apply] using he
  · intro k hk
    refine Finset.sum_eq_zero fun t _ => ?_
    exact mul_eq_zero_of_right _ (B.leviEmbedding_apply_ne F m t b hk)
  · intro k hk
    refine Finset.sum_eq_zero fun t _ => ?_
    exact mul_eq_zero_of_left (B.leviEmbedding_apply_ne F m a t hk.symm) _

private theorem eventually_ratio_ne (c : F) {a b : ℕ} (hab : a ≠ b) :
    ∀ᶠ t : Fˣ in cofinite, (t.val ^ a)⁻¹ * (t.val ^ b) ≠ c := by
  let p : F[X] := X ^ b - C c * X ^ a
  have hp : p ≠ 0 := by
    have hc : p.coeff b = 1 := by simp [p, coeff_X_pow, Ne.symm hab]
    intro h
    simp [h] at hc
  have ht : Tendsto (fun t : Fˣ => t.val) cofinite cofinite := Units.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_eval_ne_zero_cofinite hp)] with t ht
  intro he
  apply ht
  simp only [p, eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero]
  rw [← he, mul_comm _ (t.val ^ a), mul_inv_cancel_left₀ (pow_ne_zero a t.ne_zero)]

/-- Outside finitely many exceptions the centralizer of the perturbed element
lies in the Levi, for any distinct integer exponents on the blocks. -/
theorem eventually_centralizer_le (x : B.Levi F) {d : Fin B.length → ℕ}
    (hd : Function.Injective d) : ∀ᶠ t : Fˣ in cofinite, ∀ g : GeneralLinear r F,
    Commute (B.leviEmbedding F (B.blockScalarLevi F (fun i => t ^ d i) * x)) g →
    g ∈ B.leviSubgroup F := by
  have he : ∀ᶠ t : Fˣ in cofinite, ∀ i j : Fin B.length, i ≠ j →
      ¬(blockAction (x i) (x j)).HasEigenvalue ((t.val ^ d i)⁻¹ * (t.val ^ d j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have h : ∀ᶠ t : Fˣ in cofinite, ∀ c : (blockAction (x i) (x j)).Eigenvalues,
        (t.val ^ d i)⁻¹ * (t.val ^ d j) ≠ c.val :=
      eventually_all.mpr fun c => eventually_ratio_ne c.val (hd.ne hij)
    exact h.mono fun _ h _ hx => h ⟨_,hx⟩ rfl
  filter_upwards [he] with t ht g hg
  apply (BaseChange.mem_leviSubgroup_iff_offBlock_eq_zero B g).mpr
  intro i j a b hij
  by_contra h
  have hM : g.val.submatrix (B.index i) (B.index j) ≠ 0 := fun e =>
    h (congrArg (fun M => M a b) e)
  apply ht i j hij
  simpa only [Units.val_pow_eq_pow_val] using
    blockAction_eigen (x i) (x j) (t ^ d i) (t ^ d j) hM (offBlock_intertwines B _ g hg i j)

/-- Perturb the blocks by successive powers of a single unit. -/
def scalarRay (t : Fˣ) (x : B.Levi F) : B.Levi F :=
  B.blockScalarLevi F (fun i => t ^ i.val) * x

theorem scalarRay_pow (t : Fˣ) (x : B.Levi F) (n : ℕ) :
    scalarRay B t x ^ n = B.blockScalarLevi F (fun i => t ^ (i.val * n)) * x ^ n := by
  have h : Commute (B.blockScalarLevi F (fun i => t ^ i.val)) x :=
    B.blockScalarLevi_commute F _ _
  unfold scalarRay
  rw [h.mul_pow, ← map_pow]
  simp only [pow_mul, Pi.pow_def]

theorem scalarRay_primary {x : B.Levi F} (hx : KPPrimaryLevi B x) (t : Fˣ) :
    KPPrimaryLevi B (scalarRay B t x) := fun i => (hx i).scalar_mul (t ^ i.val)

variable [CharZero F]

/-- The semisimple part has no additional ambient centralizer outside the Levi. -/
def Separated (x : B.Levi F) : Prop :=
  ∀ g ∈ semisimpleCentralizer B x, g ∈ B.leviSubgroup F

theorem semisimple_scalarRay_pow (t : Fˣ) (x : B.Levi F) (n : ℕ) :
    kpLeviSemisimple B (scalarRay B t x ^ n) =
      B.blockScalarLevi F (fun i => t ^ (i.val * n)) * kpLeviSemisimple B (x ^ n) := by
  rw [scalarRay_pow]
  exact funext fun i => kpSemisimplePart_scalar ((x ^ n) i) (t ^ (i.val * n))

theorem Separated.of_pow {x : B.Levi F} (h : Separated B (x ^ n)) : Separated B x := by
  intro g hg
  apply h
  have he : kpLeviSemisimple B (x ^ n) = kpLeviSemisimple B x ^ n :=
    funext fun i => kpSemisimplePart_pow (x i) n
  unfold semisimpleCentralizer
  rw [he, map_pow]
  exact Commute.pow_right hg n

variable [NeZero n]

theorem eventually_separated_pow (x : B.Levi F) :
    ∀ᶠ t : Fˣ in cofinite, Separated B (scalarRay B t x ^ n) := by
  have hd : Function.Injective (fun i : Fin B.length => i.val * n) :=
    fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_right (NeZero.pos n) h)
  filter_upwards [eventually_centralizer_le B (kpLeviSemisimple B (x ^ n)) hd] with t ht
  intro g hg
  unfold semisimpleCentralizer at hg
  rw [semisimple_scalarRay_pow] at hg
  exact ht g (Commute.symm hg)

/-- The exceptional set is uniform over all blockwise torsion translations. -/
theorem eventually_separated_translate (x : B.Levi F) :
    ∀ᶠ t : Fˣ in cofinite, ∀ b : Fin B.length → rootsOfUnity n F,
      Separated B (translate B (scalarRay B t x) b) ∧
      Separated B (translate B (scalarRay B t x) b ^ n) := by
  filter_upwards [eventually_separated_pow B (n := n) x] with t ht b
  have h : Separated B (translate B (scalarRay B t x) b ^ n) := by
    rw [translate_pow]
    exact ht
  exact ⟨h.of_pow B, h⟩

namespace Grouping

variable {B} {i : Fin B.length} (D : Grouping B i)

/-- Translation by a central tuple of the intermediate Levi. -/
def outerTranslate (y : B.Levi F) (v : D.Outer n F) : B.Levi F :=
  translate B y (fun k => v.val (D.e.symm k).1)

omit [NeZero n] [CharZero F] in
theorem outerTranslate_inner (y : B.Levi F) (u : D.Inner n F) (v : D.Outer n F) :
    D.outerTranslate (translate B y (fun k => (u (D.e.symm k).1).val (D.e.symm k).2)) v =
      translate B y (D.combine u v).val := by
  unfold outerTranslate translate
  rw [← mul_assoc, ← map_mul]
  rfl

/-- It suffices to match outer scalar sums where the semisimple centralizer
of the power lies in the small Levi, given the two limit formulas along the ray. -/
theorem compare_of_separated {c : ℤ} (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x)
    {Λ : Type*} [Fintype Λ] (G : Λ → Grouping B i)
    {l : Filter Fˣ} [l.NeBot] (hl : l ≤ cofinite)
    (a : ∀ k, Fˣ → (G k).Factors F) (z : ∀ k, (G k).Direction)
    (hz : ∀ k j, Function.Injective (z k j))
    (f g : Λ → B.Levi F → ℂ)
    (hreg : ∀ k (y : B.Levi F), KPPrimaryLevi B y → Separated B (y ^ n) →
      ∑' v : (G k).Outer n F, f k ((G k).outerTranslate y v) = g k (y ^ n))
    {U : relativeRoots B i n F → ℂ} {V : ℂ}
    (hf : ∀ b : relativeRoots B i n F, Tendsto
      (fun t => ∑ k, (G k).weight (a k t) (z k) (translate B x b.val) *
        f k (translate B (scalarRay B t x) b.val)) l (𝓝 (U b)))
    (hg : Tendsto (fun t => ∑ k, (G k).weight (a k t) (z k) (x ^ n) *
      g k (scalarRay B t x ^ n)) l (𝓝 V)) :
    ∑' b, U b = V := by
  refine compare_limits hζ h1 hx G a z hz
    (fun k t b => f k (translate B (scalarRay B t x) b.val))
    (fun k t => g k (scalarRay B t x ^ n)) ?_ hf hg
  filter_upwards [(eventually_separated_translate B (n := n) x).filter_mono hl] with t ht k u
  let b := fun j => (u ((G k).e.symm j).1).val ((G k).e.symm j).2
  have he := hreg k _ (translate_primary B (scalarRay_primary B hx t) b) (ht b).2
  rw [translate_pow] at he
  simp only [b, outerTranslate_inner] at he
  exact he

end Grouping

end Langlands.KazhdanPatterson.KPLeviClass
