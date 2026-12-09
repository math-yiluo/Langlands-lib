import Langlands.Algebra.SeparableTensorProof
import Langlands.Shimura.Unitary.UnitaryChartCentralizerConj

/-! # The determinant of the transported unitary tangent basis -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.Algebra.SeparableTensor Langlands.BaseChange KottwitzLocal KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}

local notation "F₀" => BaseField p
local notation "L" => PadicAlgCl p
local notation "B" => (F₀ ⊗[ℚ] A)
local notation "Bbar" => (L ⊗[ℚ] A)
local notation "σbar" => D.rationalInvolution.baseChange L
local notation "coeff" => AlgebraInvolution.changeCoefficients (A := A) (baseEmbedding p)

/-- Choose one embedding of the center from each pair exchanged by the CM involution. -/
theorem exists_typeIdempotent : ∃ e : Bbar, IsTypeIdempotent p D e := by
  classical
  let τ := (cmConjugation E K).restrictScalars ℚ
  let paired (f : K →ₐ[ℚ] L) := f.comp τ.toAlgHom
  have hpair (f : K →ₐ[ℚ] L) : paired (paired f) = f := by
    ext k
    exact congrArg f (cmConjugation_involutive E K k)
  have hne (f : K →ₐ[ℚ] L) : f ≠ paired f := by
    intro hf
    apply cmConjugation_ne_one E K
    ext k
    exact f.injective (congrArg (fun h : K →ₐ[ℚ] L => h k) hf).symm
  let a (f : K →ₐ[ℚ] L) : L := if WellOrderingRel f (paired f) then 1 else 0
  have ha (f : K →ₐ[ℚ] L) : a (paired f) = 1 - a f := by
    rcases trichotomous_of WellOrderingRel f (paired f) with h | h | h
    · simp [a, hpair, h, asymm_of WellOrderingRel h]
    · exact (hne f h).elim
    · simp [a, hpair, h, asymm_of WellOrderingRel h]
  let ev := embeddingEvaluation ℚ K L
  have hev : Function.Bijective ev :=
    embeddingEvaluationStatement ℚ K L (fun _ => IsAlgClosed.splits _)
  obtain ⟨z, hz⟩ := hev.2 a
  let inc : L ⊗[ℚ] K →ₐ[ℚ] Bbar :=
    Algebra.TensorProduct.map (AlgHom.id ℚ L) (IsScalarTower.toAlgHom ℚ K A)
  let t : L ⊗[ℚ] K →ₐ[ℚ] L ⊗[ℚ] K :=
    Algebra.TensorProduct.map (AlgHom.id ℚ L) τ.toAlgHom
  have ht (x : L ⊗[ℚ] K) (f : K →ₐ[ℚ] L) : ev (t x) f = ev x (paired f) := by
    induction x using TensorProduct.inductionOn with
    | tmul s k => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  have hσ (x : L ⊗[ℚ] K) : (σbar) (inc x) = inc (t x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s k =>
      simp only [inc, t, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        IsScalarTower.coe_toAlgHom', AlgebraInvolution.baseChange_tmul,
        D.toSecondKindInvolution.rationalInvolution_center]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hzmul : z * z = z := by
    apply hev.1
    rw [map_mul, hz]
    funext f
    change a f * a f = a f
    by_cases h : WellOrderingRel f (paired f) <;> simp [a, h]
  refine ⟨inc z, ?_, ?_, ?_⟩
  · show inc z * inc z = inc z
    rw [← map_mul, hzmul]
  · intro y
    clear hz hzmul
    induction z using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [map_add]; exact hx.add_left hx'
    | tmul s k =>
      change Commute (s ⊗ₜ[ℚ] algebraMap K A k) y
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => exact hy.add_right hy'
      | tmul u b =>
        simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]
        rw [mul_comm s u, Algebra.commutes k b]
  · rw [hσ, ← map_one inc, ← map_sub]
    congr 1
    apply hev.1
    funext f
    rw [ht, map_sub, map_one, hz, Pi.sub_apply, Pi.one_apply, ha]

private theorem coeff_smul (q : F₀) (z : B) : coeff (q • z) = baseEmbedding p q • coeff z := by
  rw [Algebra.smul_def, map_mul, AlgebraInvolution.changeCoefficients_scalar, ← Algebra.smul_def]

private theorem typeTransport_eq (e : Bbar) (g : Bbarˣ) (z : B) :
    typeTransport e g z = e * unitConjugationAlgEquiv (F := L) g⁻¹ (coeff z) := by
  simp only [typeTransport, unitConjugationAlgEquiv_apply, inv_inv]

theorem typeTransport_one (e : Bbar) (z : B) :
    typeTransport e 1 z = e * coeff z := by
  simp [typeTransport]

private theorem typeTransport_sum_smul {d : ℕ} (e : Bbar) (g : Bbarˣ)
    (b : Fin d → B) (a : Fin d → F₀) :
    typeTransport e g (∑ i, a i • b i) =
      ∑ i, baseEmbedding p (a i) • typeTransport e g (b i) := by
  simp only [typeTransport_eq, map_sum, coeff_smul, map_smul, Finset.mul_sum, mul_smul_comm]

/-- Projection to a CM type preserves independence of the base-changed skew tangent vectors. -/
theorem linearIndependent_typeTransport_one {u : UnitaryPoints p D} (V : UnitaryTangentVolume u)
    {e : Bbar} (he : IsTypeIdempotent p D e) :
    LinearIndependent L (fun i => typeTransport e 1 (V.basis i)) := by
  classical
  have hF : LinearIndependent F₀ V.basis := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hzero : IsUnitaryTangent p D (unitaryUnit p D u) 0 :=
      ⟨by simp, by simp⟩
    have h := (V.basis_spec.2 0 hzero).unique ha.symm (by simp : (0 : B) = ∑ i, (0 : F₀) • V.basis i)
    exact congrFun h
  let : Algebra F₀ L := (baseEmbedding p).toRingHom.toAlgebra
  let : IsScalarTower ℚ F₀ L :=
    IsScalarTower.of_algebraMap_eq' (baseEmbedding p).comp_algebraMap.symm
  let Φ := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ F₀ L L A
  have hΦ (z : B) : Φ ((1 : L) ⊗ₜ z) = coeff z := by
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        AlgebraInvolution.changeCoefficients_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  have hli : LinearIndependent L (fun i => coeff (V.basis i)) := by
    convert (Module.Flat.linearIndependent_one_tmul (S := L) hF).map' Φ.toLinearMap Φ.ker using 1
    funext k
    exact (hΦ (V.basis k)).symm
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let z := ∑ i, a i • coeff (V.basis i)
  have hez : e * z = 0 := by
    simpa only [z, Finset.mul_sum, mul_smul_comm, typeTransport_one] using ha
  have hs (i : Fin V.dimension) : (σbar).linear (coeff (V.basis i)) = -coeff (V.basis i) := by
    rw [← AlgebraInvolution.changeCoefficients_involution, ← map_neg]
    exact congrArg coeff (eq_neg_of_add_eq_zero_right (V.basis_spec.1 i).1)
  have hsz : (σbar) z = -z := by
    simp only [z, map_sum, map_smul, hs, smul_neg, Finset.sum_neg_distrib]
  have he'z : (1 - e) * z = 0 := by
    have h := congrArg (σbar).linear hez
    change (σbar) (e * z) = (σbar) 0 at h
    rw [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_zero, he.2.2, hsz, neg_mul,
      neg_eq_zero] at h
    exact ((Commute.one_left z).sub_left (he.2.1 z)).eq.trans h
  have hz : z = 0 := by
    calc
      z = ((1 - e) + e) * z := by rw [sub_add_cancel, one_mul]
      _ = 0 := by rw [add_mul, he'z, hez, zero_add]
  exact Fintype.linearIndependent_iff.mp hli a hz

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- Geometric conjugators to the reference point induce the same transport on its tangent
vectors, because their ratio centralizes the reference unit. -/
theorem typeTransport_conjugation {u : UnitaryPoints p D}
    (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable) {k : Bˣ} {y g : Bbarˣ}
    (hk : MulAut.conj (geometricUnit A p k) (geometricUnit A p (unitaryUnit p D u)) = y)
    (hg : g⁻¹ * y * g = geometricUnit A p (unitaryUnit p D u))
    (e : Bbar) {z : B} (hz : IsUnitaryTangent p D (unitaryUnit p D u) z) :
    typeTransport e g (unitConjugationAlgEquiv (F := F₀) k z) = typeTransport e 1 z := by
  let v := geometricUnit A p (unitaryUnit p D u)
  let l := geometricUnit A p k
  change MulAut.conj l v = y at hk
  change g⁻¹ * y * g = v at hg
  have hgv : v * g⁻¹ = g⁻¹ * y := by rw [← hg]; group
  have hlv : y * l = l * v := by rw [← hk, MulAut.conj_apply]; group
  have hh : Commute v (g⁻¹ * l) := by
    show v * (g⁻¹ * l) = (g⁻¹ * l) * v
    rw [← mul_assoc, hgv, mul_assoc, hlv, ← mul_assoc]
  have hz' : Commute v.val (coeff z) := (show Commute (unitaryUnit p D u).val z from hz.2).map coeff
  have hcz := commute_geometric_of_chart_regular c hreg hh.units_val hz'
  have hc : coeff (unitConjugationAlgEquiv (F := F₀) k z) =
      unitConjugationAlgEquiv (F := L) l (coeff z) := by
    simp only [unitConjugationAlgEquiv_apply, map_mul]
    rfl
  rw [typeTransport_eq, hc, ← unitConjugation_mul_apply, typeTransport_one,
    (unitConjugation_eq_self_iff _ _).mpr hcz]

/-- A geometrically normalized basis has determinant one relative to the conjugated
reference basis over the base field. -/
theorem exists_det_eq_one_chartTangent {u : UnitaryPoints p D}
    (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable) (V : UnitaryTangentVolume u)
    {k : Bˣ} {y g : Bbarˣ}
    (hk : MulAut.conj (geometricUnit A p k) (geometricUnit A p (unitaryUnit p D u)) = y)
    (hg : g⁻¹ * y * g = geometricUnit A p (unitaryUnit p D u))
    {Q : B → Prop} (htan : ∀ z, Q (unitConjugationAlgEquiv (F := F₀) k z) ↔
      IsUnitaryTangent p D (unitaryUnit p D u) z)
    {e : Bbar} (he : IsTypeIdempotent p D e)
    {b : Fin V.dimension → B} (hb : IsTangentBasis Q b)
    {M : Matrix (Fin V.dimension) (Fin V.dimension) L} (hM : M.det = 1)
    (hgeom : ∀ i, typeTransport e g (b i) = ∑ j, M j i • typeTransport e 1 (V.basis j)) :
    ∃ P : Matrix (Fin V.dimension) (Fin V.dimension) F₀, P.det = 1 ∧
      ∀ i, b i = ∑ j, P j i • unitConjugationAlgEquiv (F := F₀) k (V.basis j) := by
  classical
  let T := unitConjugationAlgEquiv (F := F₀) k
  have hB := (tangentBasis_map_iff T.toLinearEquiv htan V.basis).mpr V.basis_spec
  choose a ha using fun i => (hB.2 (b i) (hb.1 i)).exists
  let P : Matrix (Fin V.dimension) (Fin V.dimension) F₀ := fun j i => a i j
  have hcol (i : Fin V.dimension) :
      ∑ j, M j i • typeTransport e 1 (V.basis j) =
        ∑ j, baseEmbedding p (P j i) • typeTransport e 1 (V.basis j) := by
    rw [← hgeom i, ha i, typeTransport_sum_smul]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (baseEmbedding p (P j i) • ·)
        (typeTransport_conjugation c hreg hk hg e (V.basis_spec.1 j))
  have hmP : M = P.map (baseEmbedding p) := by
    ext j i
    have hz : ∑ l, (M l i - baseEmbedding p (P l i)) • typeTransport e 1 (V.basis l) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hcol i, sub_self]
    exact sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp (linearIndependent_typeTransport_one V he) _ hz j)
  refine ⟨P, (baseEmbedding p).injective ?_, ha⟩
  change baseEmbedding p P.det = baseEmbedding p 1
  rw [map_one, AlgHom.map_det]
  exact (congrArg Matrix.det hmP).symm.trans hM

end Langlands.Shimura.UnitaryFundamentalLemma
