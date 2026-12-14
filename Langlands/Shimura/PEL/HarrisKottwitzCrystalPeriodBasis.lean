import Langlands.Algebra.WittSemilinearGenerators
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Integral period bases over Witt vectors -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

open IsLocalRing Matrix BaseChange.Unitary WittSemilinear

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
  [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k

/-- The `r`-fold Witt Frobenius. -/
def sigma (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    ℕ → WittVector p k ≃+* WittVector p k
  | 0 => RingEquiv.refl _
  | r+1 => (sigma p k r).trans (WittVector.frobeniusEquiv p k)

theorem sigma_succ (r : ℕ) (x : W) : sigma p k (r+1) x = (σ) (sigma p k r x) := rfl

private theorem coeff_zero (r : ℕ) (x : W) : (sigma p k r x).coeff 0 = x.coeff 0 ^ p ^ r := by
  induction r with
  | zero => simp [sigma]
  | succ r ih =>
    change (WittVector.frobenius (sigma p k r x)).coeff 0 = _
    rw [WittVector.coeff_frobenius_charP, ih, pow_succ, pow_mul]

variable [IsAlgClosed k]

private theorem lang [DecidableEq ι] (r : ℕ) (hr : 0 < r) (A : GL ι W) :
    ∃ Y : GL ι W, (sigma p k r).toRingHom.mapMatrix Y.val = Y.val * A.val := by
  have hp := (WittVector.irreducible p (k := k)).maximalIdeal_eq
  let e : ResidueField W ≃+* k := (Ideal.quotEquivOfEq hp).trans WittVector.quotientPEquiv
  have he (x : W) : e (residue W x) = x.coeff 0 := rfl
  have : IsAlgClosed (ResidueField W) := IsAlgClosed.of_ringEquiv k _ e.symm
  have : CharP (ResidueField W) p := charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  have : IsAdicComplete (maximalIdeal W) W := by rw [hp]; infer_instance
  have hs : (residue W).comp (sigma p k r).toRingHom =
      (langPowerMap (ResidueField W) p r (ResidueField W)).comp (residue W) := by
    ext x
    apply e.injective
    change e (residue W (sigma p k r x)) = e (residue W x ^ p ^ r)
    rw [map_pow, he, he, coeff_zero]
  have hq : 2 ≤ p ^ r := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hr.ne' p)
  obtain ⟨Y,hY⟩ := langSurjective_lift_gl p r hq hp (sigma p k r).toRingHom (map_natCast _ _) hs A
  exact ⟨Y, congrArg Units.val (inv_mul_eq_iff_eq_mul.mp hY)⟩

variable {M N : Type*} [AddCommGroup M] [Module (WittVector p k) M] [AddCommGroup N] [Module (WittVector p k) N]

omit [CharP k p] [PerfectRing k p] [IsAlgClosed k] in
private theorem change_map [DecidableEq ι] (f : M →+ N) (s : W →+* W)
    (hf : ∀ a x, f (a • x) = s a • f x) (A : Matrix ι ι W) (v : ι → M) :
    f ∘ changeFamily A v = changeFamily (s.mapMatrix A) (f ∘ v) := by
  funext i
  simp only [Function.comp_apply, changeFamily, map_sum, hf]
  rfl

/-- Equal images of a Frobenius-semilinear map and a linear injection give
an integral basis on which the maps agree. -/
theorem exists_basis (r : ℕ) (hr : 0 < r) (b : Module.Basis ι W M) (f g : M →+ N)
    (hf : ∀ a x, f (a • x) = sigma p k r a • f x) (hg : ∀ (a : W) x, g (a • x) = a • g x)
    (hi : Function.Injective g) (he : Set.range f = Set.range g) :
    ∃ c : Module.Basis ι W M, ∀ i, f (c i) = g (c i) := by
  classical
  have gl (A : Matrix ι ι W) : g ∘ changeFamily A b = changeFamily A (g ∘ b) := by
    funext i
    simp only [Function.comp_apply, changeFamily, map_sum, hg]
  choose v hv using fun i => show f (b i) ∈ Set.range g from he ▸ Set.mem_range_self (f := f) (b i)
  choose w hw using fun i => show g (b i) ∈ Set.range f from he.symm ▸ Set.mem_range_self (f := g) (b i)
  obtain ⟨A,hA⟩ := exists_changeFamily b v b.span_eq
  obtain ⟨B,hB⟩ := exists_changeFamily b w b.span_eq
  let C := (sigma p k r).toRingHom.mapMatrix B
  have ha : changeFamily A (g ∘ b) = f ∘ b := by rw [← gl, hA]; exact funext hv
  have hc : changeFamily C (f ∘ b) = g ∘ b := by
    rw [← change_map f (sigma p k r).toRingHom hf, hB]; exact funext hw
  have hinv : C*A = 1 := by
    have hb : changeFamily (C*A) b = b := by
      have hh : g ∘ changeFamily (C*A) b = g ∘ b := by rw [gl, changeFamily_mul, ha, hc]
      exact funext fun i => hi (congrFun hh i)
    apply Matrix.ext
    intro i j
    have hh := congrArg (fun x => b.repr x j) (congrFun hb i)
    simpa [changeFamily, Finsupp.finsetSum_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.one_apply, eq_comm] using hh
  let U : GL ι W := ⟨C,A,hinv,mul_eq_one_comm.mp hinv⟩
  obtain ⟨Y,hY⟩ := lang r hr U
  have htop : ⊤ ≤ Submodule.span W (Set.range (changeFamily Y.val b)) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have hb : changeFamily Y.inv (changeFamily Y.val b) = b := by
      rw [← changeFamily_mul, Y.inv_val, changeFamily_one]
    exact (congrFun hb i) ▸ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self (f := changeFamily Y.val b) j)))
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ htop (Module.finrank_eq_card_basis b).symm, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  have hh : f ∘ changeFamily Y.val b = g ∘ changeFamily Y.val b := by
    rw [change_map f (sigma p k r).toRingHom hf, hY, changeFamily_mul, gl]
    exact congrArg (changeFamily Y.val) hc
  exact fun i => congrFun hh i

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
