import Langlands.HarmonicAnalysis.UnitConjugation.CenterDecomposition
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalMeasure
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Topology.Instances.Matrix

/-! # A common left quotient and compact control for Cartan orbital tests -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory Module QuotientIntegration Set
open scoped Matrix _root_.Topology

universe u v w

section OrbitPoint

variable (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A] (x : A)

local notation "C" => Subalgebra.centralizer F (Set.singleton x)
local notation "H" => conjugationCentralizer x
local notation "Q" => LeftQuotient H

/-- On a commutative centralizer the orbit maps of all slice points use the
same left quotient. -/
def cartanOrbitalPoint (hC : ∀ y z : C, y * z = z * y) (p : Q × C) : A :=
  descend H (fun g : Aˣ => ((g⁻¹ : Aˣ) : A) * (p.2 : A) * (g : A))
    (by
      intro h g
      have hval : (h.val : A) ∈ C := (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
        ((mem_conjugationCentralizer_iff x h.val).1 h.property).symm
      have hc : (h.val : A) * (p.2 : A) = (p.2 : A) * (h.val : A) :=
        congrArg Subtype.val (hC ⟨(h.val : A), hval⟩ p.2)
      have hy : ((h.val⁻¹ : Aˣ) : A) * (p.2 : A) * (h.val : A) = p.2 := by
        rw [mul_assoc, ← hc, ← mul_assoc, Units.inv_mul, one_mul]
      simp only [mul_inv_rev, Units.val_mul]
      calc
        _ = ((g⁻¹ : Aˣ) : A) * (((h.val⁻¹ : Aˣ) : A) * (p.2 : A) * (h.val : A)) * (g : A) := by
          simp only [mul_assoc]
        _ = _ := by rw [hy]) p.1

@[simp]
theorem cartanOrbitalPoint_mk (hC : ∀ y z : C, y * z = z * y) (g : Aˣ) (y : C) :
    cartanOrbitalPoint F x hC (leftQuotientMap H g, y) =
      ((g⁻¹ : Aˣ) : A) * (y : A) * (g : A) := rfl

/-- The joint orbit map is continuous in the quotient variable and the slice point. -/
theorem continuous_cartanOrbitalPoint [TopologicalSpace A] [IsTopologicalRing A]
    (hC : ∀ y z : C, y * z = z * y) : Continuous (cartanOrbitalPoint F x hC) := by
  apply ((leftQuotient_isOpenQuotientMap H).prodMap
    (IsOpenQuotientMap.id (X := C))).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : Aˣ × C => ((p.1⁻¹ : Aˣ) : A) * (p.2 : A) * (p.1 : A))
  exact ((Units.continuous_coe_inv.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).mul (Units.continuous_val.comp continuous_fst)

/-- The base point of the family gives its usual orbital point map. -/
theorem cartanOrbitalPoint_base (hC : ∀ y z : C, y * z = z * y) (q : Q) :
    cartanOrbitalPoint F x hC (q, ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩) =
      orbitalPoint x q := by
  induction q using Quotient.inductionOn with
  | h g => rfl

end OrbitPoint

/-- On a neighborhood of a point with a basis of central powers in its
commutative centralizer, each test pulled back by the joint orbit map is
bounded in norm by a single orbital test at the base point. -/
def CartanOrbitalMajorantStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [LocallyCompactSpace F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] [T2Space A] [CompactOpenExhaustion A]
    (x : A),
    let C := Subalgebra.centralizer F ({x} : Set A)
    let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
    ∀ (hC : ∀ y z : C, y * z = z * y) (ι : Type w) [Fintype ι]
      (b : Basis ι F C) (z : ι → C) (d : ι → ℕ),
      (∀ i, (z i : A) ∈ Subalgebra.center F A) → (∀ i, b i = z i * xC ^ d i) →
      ∃ U : Set C, U ∈ 𝓝 xC ∧ ∀ f : SchwartzBruhat A, ∃ m : SchwartzBruhat A,
        ∀ y ∈ U, ∀ q : LeftQuotient (conjugationCentralizer x),
          ‖f (cartanOrbitalPoint F x hC (q, y))‖ ≤ ‖orbitalIntegrand x m q‖

theorem cartanOrbitalMajorant : CartanOrbitalMajorantStatement.{u, v, w} := by
  classical
  intro F _ _ A _ _ _ _ _ _ _ x
  dsimp only
  intro hC ι _ b z d hz hb
  let C := Subalgebra.centralizer F ({x} : Set A)
  let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
  have : IsModuleTopology F C := isModuleTopology_submodule C.toSubmodule
  let eval (c : ι → F) (a : A) : A := ∑ i, c i • ((z i : A) * a ^ d i)
  have heval : Continuous (fun p : (ι → F) × A => eval p.1 p.2) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul (continuous_const.mul (continuous_snd.pow _))
  have hConj (g : Aˣ) (c : ι → F) (a : A) :
      conjugationLinearEquiv F g (eval c a) = eval c (conjugationLinearEquiv F g a) := by
    let τ := (MulSemiringAction.toRingAut (ConjAct Aˣ) A) (ConjAct.toConjAct g)
    have hτ (a : A) : τ a = conjugationLinearEquiv F g a := rfl
    have hfix (i : ι) : τ (z i : A) = z i := by
      rw [hτ, conjugationLinearEquiv_apply, Subalgebra.mem_center_iff.mp (hz i) (g : A),
        mul_assoc, Units.mul_inv, mul_one]
    simp only [eval, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hτ, ← hτ, map_mul, hfix, map_pow]
  let M (y : C) : Matrix ι ι F := b.toMatrix (fun i => z i * y ^ d i)
  let c : C → ι → F := b.equivFun
  let r (y : C) : ι → F := (M y)⁻¹ *ᵥ c xC
  have hc : Continuous c := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
  have hM : Continuous M := continuous_pi fun i => continuous_pi fun j => by
    change Continuous fun y : C => c (z j * y ^ d j) i
    exact ((continuous_apply i).comp hc).comp (continuous_const.mul (continuous_id.pow _))
  have hMX : M xC = 1 := by
    change b.toMatrix (fun i => z i * xC ^ d i) = 1
    rw [show (fun i => z i * xC ^ d i) = b from funext fun i => (hb i).symm]
    exact b.toMatrix_self
  have hr : ContinuousAt r xC := by
    have hi : ContinuousAt (fun m : Matrix ι ι F => m⁻¹) (M xC) := by
      apply continuousAt_matrix_inv
      rw [hMX, Matrix.det_one, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    exact ((continuous_id.matrix_mulVec continuous_const).continuousAt).comp (hi.comp hM.continuousAt)
  have hunit : ∀ᶠ y in 𝓝 xC, IsUnit (M y).det := by
    have h₀ : (M xC).det ≠ 0 := by simp [hMX]
    exact ((hM.matrix_det).continuousAt.eventually_ne h₀).mono fun _ h => isUnit_iff_ne_zero.mpr h
  have hRecover (y : C) (hy : IsUnit (M y).det) : eval (r y) (y : A) = x := by
    have h : (∑ i, r y i • (z i * y ^ d i) : C) = xC := by
      apply b.equivFun.injective
      change c (∑ i, r y i • (z i * y ^ d i)) = c xC
      have hmatrix : c (∑ i, r y i • (z i * y ^ d i)) = M y *ᵥ r y := by
        ext i
        simp only [c, M, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Basis.toMatrix_apply, Basis.equivFun_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hmatrix, show r y = (M y)⁻¹ *ᵥ c xC from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hy, Matrix.one_mulVec]
    simpa only [map_sum, map_smul, map_mul, map_pow, Subalgebra.val_apply, eval] using
      congrArg C.val h
  obtain ⟨V, hV, hVr⟩ := exists_compact_mem_nhds (r xC)
  let U : Set C := {y | IsUnit (M y).det ∧ r y ∈ V}
  refine ⟨U, hunit.and (hr hVr), fun f => ?_⟩
  let K := (fun p : (ι → F) × A => eval p.1 p.2) '' (V ×ˢ tsupport (f : A → ℂ))
  have hK : IsCompact K := (hV.prod f.hasCompactSupport).image heval
  obtain ⟨L, hLc, hLo, hKL⟩ := CompactOpenExhaustion.exists_superset K hK
  obtain ⟨D, hD⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let m : SchwartzBruhat A := (D : ℂ) • Hecke.TestFunction.characteristic ⟨hLc.isClosed, hLo⟩ hLc
  refine ⟨m, ?_⟩
  intro y hy q
  induction q using Quotient.inductionOn with
  | h g =>
    let Y := cartanOrbitalPoint F x hC (leftQuotientMap (conjugationCentralizer x) g, y)
    let X := orbitalPoint x (leftQuotientMap (conjugationCentralizer x) g)
    change ‖f Y‖ ≤ ‖m X‖
    have hEq : eval (r y) Y = X := by
      change eval (r y) (conjugationLinearEquiv F g⁻¹ (y : A)) = conjugationLinearEquiv F g⁻¹ x
      rw [← hConj, hRecover y hy.1]
    by_cases h : f Y = 0
    · simp [h]
    · have hL : X ∈ (L : Set A) := hKL ⟨(r y, Y), ⟨hy.2, subset_tsupport _ h⟩, hEq⟩
      change ‖f Y‖ ≤ ‖(D : ℂ) * (L : Set A).indicator (fun _ => (1 : ℂ)) X‖
      rw [indicator_of_mem hL, mul_one, Complex.norm_real]
      exact (hD Y).trans (le_abs_self D)

end Langlands.HarmonicAnalysis.UnitConjugation
