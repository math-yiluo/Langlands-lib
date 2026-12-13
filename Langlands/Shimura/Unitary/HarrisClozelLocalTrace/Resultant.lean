import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Interpolation
import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Packing
import Langlands.Shimura.Unitary.HarrisClozelLocalTraceStatement
import Langlands.BaseChange.RegularSetOpenConull
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A regular direction and a uniform bound on multiplicity
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open MeasureTheory Langlands.Analysis Langlands.JacquetLanglands Langlands.BaseChange
open scoped Matrix
open _root_.Polynomial

section Pencil
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

private def pencil (A B : Matrix (Fin n) (Fin n) R) : R[X] :=
  ((X : R[X]) • B.map (C : R →+* R[X]) - A.map (C : R →+* R[X])).det

private theorem pencil_map (f : R →+* S) (A B : Matrix (Fin n) (Fin n) R) :
    (pencil A B).map f = pencil (A.map f) (B.map f) := by
  change mapRingHom f (pencil A B) = _
  unfold pencil
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul]

private theorem pencil_mul (A B : Matrix (Fin n) (Fin n) R) :
    pencil (A * B) B = A.charpoly * C B.det := by
  unfold pencil Matrix.charpoly
  rw [RingHom.map_det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  have hscalar : Matrix.scalar (Fin n) (X : R[X]) = (X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.scalar, Matrix.smul_apply]
  rw [Matrix.charmatrix, hscalar, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    ← map_mul]
  rfl

end Pencil

section Algebra
variable {k E : Type} [Field k] [Field E] [Algebra k E] {n m : ℕ}
  (σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E))

private theorem pencil_unit (g : GeneralLinear n E) :
    pencil g.val (σ g.val) = C (σ g.val).det * (σ.twistedNorm g).val.charpoly := by
  have h : (σ.twistedNorm g).val * σ g.val = g.val := by
    change (g.val * ((σ.units g)⁻¹).val) * (σ.units g).val = g.val
    rw [mul_assoc, Units.inv_mul, mul_one]
  rw [mul_comm, ← pencil_mul, h]

private theorem pencil_regular [CharZero E] (g : GeneralLinear n E) :
    let p := pencil g.val (σ g.val)
    p.resultant p.derivative n (n-1) ≠ 0 ↔ IsRegularSemisimple (σ.twistedNorm g) := by
  dsimp only
  rw [pencil_unit, derivative_C_mul, resultant_C_mul_left, resultant_C_mul_right]
  have hd : (σ g.val).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.mp (σ.units g).isUnit).ne_zero
  let q := (σ.twistedNorm g).val.charpoly
  have hq : q.natDegree = n := by simp [q, Matrix.charpoly_natDegree_eq_dim]
  have he : q.resultant q.derivative n (n - 1) = q.resultant q.derivative := by
    rw [natDegree_derivative, hq]
  simp only [ne_eq, mul_eq_zero, pow_ne_zero _ hd, false_or]
  change q.resultant q.derivative n (n - 1) ≠ 0 ↔ q.Separable
  rw [he, ← isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)]
  rfl
end Algebra

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)
local notation "Mat" => Matrix (Fin n) (Fin n) E

abbrev Entry (n : ℕ) := Bool × Fin n × Fin n

def entries (A : Mat) : Entry n → E
  | (false,i,j) => A i j
  | (true,i,j) => c (A j.rev i.rev)

def symbolic (E : Type) [Field E] (n : ℕ) : MvPolynomial (Entry n) E :=
  let X := fun b : Bool => Matrix.of fun i j : Fin n => MvPolynomial.X (b,i,j)
  let p := pencil (X false) (X true)
  p.resultant p.derivative n (n-1)

def detect (A : Mat) := MvPolynomial.eval (entries c A) (symbolic E n)

lemma detect_eq (A : Mat) :
    let p := pencil A (Matrix.of fun i j => c (A j.rev i.rev))
    detect c A = p.resultant p.derivative n (n-1) := by
  unfold detect symbolic
  dsimp only
  rw [← resultant_map_map, ← derivative_map, pencil_map]
  have he : (Matrix.of (fun i j : Fin n => MvPolynomial.X (false,i,j))).map
      (MvPolynomial.eval (entries c A)) = A := by ext; simp [entries]
  have he' : (Matrix.of (fun i j : Fin n => MvPolynomial.X (true,i,j))).map
      (MvPolynomial.eval (entries c A)) = Matrix.of fun i j => c (A j.rev i.rev) := by
    ext; simp [entries]
  rw [he,he']

include hc in
lemma detect_unit (g : GeneralLinear n E) :
    let σ := quasiSplitInvolution n c hc
    let p := pencil g.val (σ g.val)
    detect c g.val = p.resultant p.derivative n (n-1) := by
  have he : Matrix.of (fun i j => c (g j.rev i.rev)) = (quasiSplitInvolution n c hc) g.val := by
    change _ = (theta c hc n g⁻¹).val
    ext i j
    rw [theta_entry,inv_inv]
    rfl
  rw [detect_eq]; dsimp only; rw [he]

lemma detect_iff [CharZero E] (g : GeneralLinear n E) : detect c g.val ≠ 0 ↔
    IsRegularSemisimple ((quasiSplitInvolution n c hc).twistedNorm g) := by
  rw [detect_unit c hc]
  exact pencil_regular _ _

def weight (n : ℕ) := n*(n-1)+n*n

lemma detect_scale (A : Mat) {s : E} (hs : c s = s) :
    detect c (s • A) = s ^ weight n * detect c A := by
  let B := Matrix.of fun i j : Fin n => c (A j.rev i.rev)
  have he : Matrix.of (fun i j => c ((s • A) j.rev i.rev)) = s • B := by
    ext; simp [Matrix.smul_apply,B,map_mul,hs]
  have ht : pencil (s • A) (s • B) = C (s^n) * pencil A B := by
    unfold pencil
    have hl (M : Mat) : (s • M).map (C : E →+* E[X]) = C s • M.map (C : E →+* E[X]) := by
      ext; simp [Matrix.smul_apply]
    rw [hl,hl,smul_comm X,← smul_sub,Matrix.det_smul,Fintype.card_fin,map_pow]
  rw [detect_eq,detect_eq]
  rw [he,ht,derivative_C_mul,resultant_C_mul_left,resultant_C_mul_right,weight,
    pow_add, pow_mul,pow_mul,mul_assoc]

open ValuativeRel GeneralLinear.Iwasawa
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [TopologicalSpace k] [IsModuleTopology k E] {π : Eˣ} (hp : IsUniformizingElement (valuation E) π)

lemma detect_perturb {u : GeneralLinear n E} (hu : u ∈ integral E n) (g : GeneralLinear n E) :
    valuation E (detect c (perturb c hc u g).val) = valuation E (detect c g.val) := by
  let σ := quasiSplitInvolution n c hc
  have ht : (σ.twistedNorm (perturb c hc u g)).val.charpoly = (σ.twistedNorm g).val.charpoly := by
    have he : σ.twistedNorm (perturb c hc u g) = u * σ.twistedNorm g * u⁻¹ := by
      change perturb c hc u g * theta c hc n (perturb c hc u g) = u * (g * theta c hc n g) * u⁻¹
      unfold perturb
      rw [map_mul,map_mul,map_inv,theta_twice]
      group
    rw [he,Units.val_mul,Units.val_mul,Matrix.charpoly_mul_comm,← mul_assoc,Units.inv_mul,one_mul]
  have hd : valuation E (σ (perturb c hc u g).val).det = valuation E (σ g.val).det := by
    change valuation E (theta c hc n (perturb c hc u g)⁻¹).val.det = valuation E (theta c hc n g⁻¹).val.det
    unfold perturb
    rw [mul_inv_rev, mul_inv_rev, inv_inv, map_mul, map_mul, theta_twice, Units.val_mul,
      Units.val_mul, Matrix.det_mul,Matrix.det_mul,map_mul,map_mul,det_integral hu,
      det_integral (theta_integral c hc (inv_mem hu)),one_mul,mul_one]
  rw [detect_unit c hc,detect_unit c hc]
  rw [pencil_unit,pencil_unit,derivative_C_mul,derivative_C_mul,resultant_C_mul_left,
    resultant_C_mul_right,resultant_C_mul_left,resultant_C_mul_right,ht]
  simp only [map_mul,map_pow,hd,σ]

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear.Iwasawa ValuativeRel JacquetLanglands _root_.Polynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)
local notation "Mat" => Matrix (Fin n) (Fin n) E

lemma reverse_line : ∃ D : ℕ, ∀ (A B : Mat), ∃ f : E[X], f.natDegree ≤ D ∧
    ∀ z, c z = z → f.eval z = detect c (A - z • B) := by
  obtain ⟨D,h⟩ := line_degree (symbolic E n)
  refine ⟨D,fun A B => ?_⟩
  obtain ⟨f,hf,he⟩ := h (entries c A) (entries c (-B))
  refine ⟨f,hf,fun z hz => ?_⟩
  rw [he,detect]
  have hh : (fun i => entries c A i + z * entries c (-B) i) = entries c (A - z • B) := by
    funext ⟨i,u,v⟩
    cases i <;> simp [entries,Matrix.smul_apply,sub_eq_add_neg,hz]
  rw [hh]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [TopologicalSpace k] [IsModuleTopology k E] {π : Eˣ} (hp : IsUniformizingElement (valuation E) π)

/-- The diagonal direction used to interpolate on the space of matrices. -/
def direction (n : ℕ) (i : Fin n) : ℤ := i.val

include hp hc in
lemma direction_regular [CharZero E] : detect c (torus π (direction n)).val ≠ 0 := by
  rw [detect_iff c hc]
  let a := direction n
  let d (i : Fin n) : E := (π : E)^a i * (c ((π : E)^a i.rev))⁻¹
  have hd (i : Fin n) : valuation E (d i) = valuation E (π : E)^(a i - a i.rev) := by
    rw [show d i = (π : E)^a i * (c ((π : E)^a i.rev))⁻¹ from rfl, map_mul,
      map_inv₀,val_c c hc,map_zpow₀,map_zpow₀,zpow_sub₀ (valuation_pos _ π).ne',div_eq_mul_inv]
  have hi : Function.Injective d := by
    intro i j he
    have ht := (zpow_right_strictAnti₀ (valuation_pos _ π) hp.1).injective
      ((hd i).symm.trans ((congrArg (valuation E) he).trans (hd j)))
    simp only [a,direction,Fin.val_rev] at ht
    exact Fin.ext (by omega)
  have he : (torus π a * theta c hc n (torus π a)).val = Matrix.diagonal d := by
    ext i j
    rw [Units.val_mul,torus_val,Matrix.diagonal_mul,theta_entry,torus_inv_val]
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,Units.val_inv_eq_inv_val,
        Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,map_inv₀]
    have ht : j.rev ≠ i.rev := fun e => h (by simpa using congrArg Fin.rev e.symm)
    rw [Matrix.diagonal_apply_ne _ ht,Matrix.diagonal_apply_ne _ h,map_zero,mul_zero]
  change (torus π a * theta c hc n (torus π a)).val.charpoly.Separable
  rw [he,Matrix.charpoly_diagonal]
  exact separable_prod_X_sub_C_iff.mpr hi

include hp hc in
lemma saving [CharZero E] :
    ∃ (D : ℕ) (b : ℤ), ∀ h : ℕ, ∃ z : Digits h → E,
      (∀ i, valuation E (z i) ≤ 1) ∧
      ∀ (u : GeneralLinear n E), u ∈ integral E n → ∀ (M : Mat) (J : Finset (Digits h)) (r : ℤ),
      b < r - (weight n + (D:ℤ))*(2*h) →
      (∀ i ∈ J, ∃ g : Mat, valuation E (detect c g) ≤ valuation E (π : E)^r ∧
        M = g + z i • (perturb c hc u (torus π (direction n))).val) → J.card ≤ D := by
  obtain ⟨D,hD⟩ := reverse_line (n := n) c
  obtain ⟨b,hb⟩ := hp.2 _ (direction_regular (n := n) c hc hp)
  refine ⟨D,b,fun h => ?_⟩
  obtain ⟨z,hc',hl,hu,hs⟩ := samples hp c hc h
  refine ⟨z,hu,fun u hu' M J r hr hJ => ?_⟩
  let A := perturb c hc u (torus π (direction n))
  obtain ⟨f,hf,he⟩ := hD A.val M
  have h0 : ∀ i, z i ≠ 0 := by
    intro i h'
    have ht := hl i
    rw [h',map_zero] at ht
    exact (zpow_pos (valuation_pos _ π) _).not_ge ht
  by_contra! hlt
  obtain ⟨I,hI,hcard⟩ := Finset.exists_subset_card_eq (show D+1 ≤ J.card by omega)
  have hev (i) (hi : i ∈ I) : valuation E (f.eval (z i)⁻¹) ≤
      valuation E (π : E)^(r + (weight n:ℤ) * -(2*h)) := by
    obtain ⟨g,hg,hg'⟩ := hJ i (hI hi)
    change M = g + z i • A.val at hg'
    have hz : c (z i)⁻¹ = (z i)⁻¹ := by rw [map_inv₀,hc']
    rw [he _ hz, hg',smul_add, inv_smul_smul₀ (h0 i),
      show A.val - ((z i)⁻¹ • g + A.val) = (-(z i)⁻¹) • g by rw [neg_smul]; abel,
      detect_scale c g (by rw [map_neg,hz]),map_mul,map_pow,(valuation E).map_neg,map_inv₀,
      mul_comm,zpow_add₀ (valuation_pos _ π).ne',mul_comm (weight n:ℤ),zpow_mul,zpow_natCast,zpow_neg]
    exact mul_le_mul' hg (pow_le_pow_left₀ zero_le (inv_anti₀ (zpow_pos (valuation_pos _ π) _) (hl i)) _)
  have ht := sample_bound hf h0 hu hs I hcard hev
  rw [he _ (map_zero c),zero_smul,sub_zero,detect_perturb c hc hu',hb] at ht
  apply (zpow_right_strictAnti₀ (valuation_pos _ π) hp.1 ?_).not_ge ht
  linarith

end Langlands.Shimura.ClozelPadicPlace.Lattice
