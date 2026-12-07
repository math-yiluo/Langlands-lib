import Langlands.Representation.Archimedean.RealLanglandsDominanceClasses
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueTransfer
import Langlands.Representation.Archimedean.RealStandardLeviWitness
import Langlands.Representation.Archimedean.RealLeviParabolicIntegration

/-! # Leading pairings and the action of one Levi class -/

noncomputable section

open MeasureTheory Filter Finset
open scoped TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealLanglandsDominance

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean RealInducedStandardBound RealLeviChart RealLeviSlices
  RealLeviDuality RealLeviPairing RealLeviProducts RealLeviDensity RealLeviWitness
  RealInducedTorusCore RealStrictCharacterLanglandsQuotient
open PartialJacquet RealPrincipalSeriesDuality RealInducedBlockBound

attribute [local instance] measurableSpaceK

variable {c : ℕ} {s : Fin c → ℕ} {ds es : List RealBlock}

/-- The leading pairings for two identical matrix coefficients vanish together when the
normalizing characters have the same absolute value. -/
theorem theta_eq_zero_iff_of_mc
    (hds : realRank ds = ∑ i, s i) (hes : realRank es = ∑ i, s i)
    (hantiD : ∀ p q : Fin (∑ i, s i), p ≤ q →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p)
    (hantiE : ∀ p q : Fin (∑ i, s i), p ≤ q →
      realPositionBlockExponent es q ≤ realPositionBlockExponent es p)
    (hstrictD : ∀ p q : Fin (∑ i, s i), cls s p < cls s q →
      realPositionBlockExponent ds q < realPositionBlockExponent ds p)
    (hstrictE : ∀ p q : Fin (∑ i, s i), cls s p < cls s q →
      realPositionBlockExponent es q < realPositionBlockExponent es p)
    (hscale : scaleExponent s (fun l => (GramFormula.realPositionExponent ds l).re) =
      scaleExponent s (fun l => (GramFormula.realPositionExponent es l).re))
    {u : DualSpace (∑ i, s i) ds} {z : DualSpace (∑ i, s i) es}
    {w : StdSpace (∑ i, s i) ds} {h : StdSpace (∑ i, s i) es}
    (hmc : ∀ g : Langlands.GeneralLinear (∑ i, s i) ℝ,
      ∫ κ, (u : Langlands.GeneralLinear (∑ i, s i) ℝ → ℂ)
          ((κ : Langlands.GeneralLinear (∑ i, s i) ℝ) * g) *
          (w : Langlands.GeneralLinear (∑ i, s i) ℝ → ℂ) κ ∂haarK (∑ i, s i) =
        ∫ κ, (z : Langlands.GeneralLinear (∑ i, s i) ℝ → ℂ)
          ((κ : Langlands.GeneralLinear (∑ i, s i) ℝ) * g) *
          (h : Langlands.GeneralLinear (∑ i, s i) ℝ → ℂ) κ ∂haarK (∑ i, s i)) :
    theta (sz := s) (slots ds (∑ i, s i)) u w = 0 ↔
      theta (sz := s) (slots es (∑ i, s i)) z h = 0 := by
  obtain ⟨K, hK, hD⟩ := tendsto_scaled realLeviChartIntegrable realLeviParabolicIntegration
    hds hantiD hstrictD u.2 w.2
  obtain ⟨L, hL, hE⟩ := tendsto_scaled realLeviChartIntegrable realLeviParabolicIntegration
    hes hantiE hstrictE z.2 h.2
  have hD' := hD.norm
  have hE' := hE.norm
  simp only [norm_mul, norm_inv] at hD' hE'
  simp_rw [norm_scaleChar (isSignedPower ds), hscale, hmc] at hD'
  simp_rw [norm_scaleChar (isSignedPower es)] at hE'
  have he := tendsto_nhds_unique hD' hE'
  have hK0 : ‖(K : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast hK.ne')
  have hL0 : ‖(L : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast hL.ne')
  rw [← norm_eq_zero (a := theta (sz := s) (slots ds (∑ i, s i)) u w),
    ← norm_eq_zero (a := theta (sz := s) (slots es (∑ i, s i)) z h)]
  exact ⟨fun h0 => (mul_eq_zero.mp (he.symm.trans (by simp [h0]))).resolve_left hL0,
    fun h0 => (mul_eq_zero.mp (he.trans (by simp [h0]))).resolve_left hK0⟩

variable {dss : Fin c → List RealBlock}

/-- A product form with a common rank function for the classes. -/
abbrev ClassProductForm {m : ℕ} (u : DualSpace (∑ j, s j) (flat dss))
    (C : Fin m → ℂ) (v : Fin m → ∀ j, DualSpace (s j) (cl dss j)) : Prop :=
  IsProdForm s u C fun a j => (v a j : Langlands.GeneralLinear (s j) ℝ → ℂ)

theorem exists_classProductForm (hs : sz dss = s) (u : DualSpace (∑ j, s j) (flat dss)) :
    ∃ (m : ℕ) (C : Fin m → ℂ) (v : Fin m → ∀ j, DualSpace (s j) (cl dss j)),
      ClassProductForm u C v := by
  subst s
  exact exists_isProdForm u

/-- The class quotient map commutes with the free-algebra action. -/
theorem mk_class_lift {n : ℕ} (ds : List RealBlock)
    (b : FreeAlgebra ℂ (Matrix.unitaryGroup (Fin n) ℝ ⊕
      (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ))) (v : DualSpace n ds) :
    (nullSpace n ds).mkQ (FreeAlgebra.lift ℂ (GKModuleDensity.gens
      (principalSeriesRep ℝ n (dualChar (realPositionCharacter ds)))
      (principalSeriesLie ℝ n (dualChar (realPositionCharacter ds)))) b v) =
      FreeAlgebra.lift ℂ (GKModuleDensity.gens (zRep n ds) (zLie n ds)) b
        ((nullSpace n ds).mkQ v) := by
  apply lift_intertwine
  intro g x
  cases g <;> rfl

/-- If the free algebra element scales the class factors by a scalar in the class quotient,
the leading pairing agrees with that for the same scalar applied to the global vector. -/
theorem theta_classLift_eq (hs : sz dss = s) {m : ℕ}
    {u : DualSpace (∑ j, s j) (flat dss)} (h : StdSpace (∑ j, s j) (flat dss))
    {C : Fin m → ℂ} {v : Fin m → ∀ j, DualSpace (s j) (cl dss j)}
    (hu : ClassProductForm u C v) (i : Fin c)
    (b : FreeAlgebra ℂ (Matrix.unitaryGroup (Fin (s i)) ℝ ⊕
      (ℂ ⊗[ℝ] Matrix (Fin (s i)) (Fin (s i)) ℝ))) (r : ℂ)
    (hb : ∀ a, FreeAlgebra.lift ℂ (GKModuleDensity.gens (zRep (s i) (cl dss i))
      (zLie (s i) (cl dss i))) b ((nullSpace (s i) (cl dss i)).mkQ (v a i)) =
      r • (nullSpace (s i) (cl dss i)).mkQ (v a i)) :
    theta (sz := s) (slots (flat dss) (∑ j, s j)) (classLift s i (flat dss) b u) h =
      theta (sz := s) (slots (flat dss) (∑ j, s j))
        ((r • u : DualSpace (∑ j, s j) (flat dss)) : Langlands.GeneralLinear (∑ j, s j) ℝ → ℂ) h := by
  subst s
  classical
  let w (a : Fin m) := FreeAlgebra.lift ℂ (GKModuleDensity.gens (repC dss i) (lieC dss i)) b (v a i)
  have hw (a : Fin m) : w a - r • v a i ∈ nullSpace (sz dss i) (cl dss i) := by
    rw [← Submodule.ker_mkQ (nullSpace (sz dss i) (cl dss i)), LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
    exact (mk_class_lift (cl dss i) b (v a i)).trans (hb a)
  have hu' := isProdForm_lift hu i b
  apply theta_congr (classLift (sz dss) i (flat dss) b u).2 (r • u).2 h.2
  intro J hJ hall κ
  obtain ⟨Js, hJs, rfl⟩ := exists_split (fun i => (slots (cl dss i) (sz dss i)).length) J
    (hJ.trans (length_slots_flat dss))
  have hκ (j : Fin c) : (κ j : Langlands.GeneralLinear (sz dss j) ℝ) ∈
      unitaryCompact ℝ (sz dss j) := (κ j).2
  let Ls j := withModes (slots (cl dss j) (sz dss j)) (Js j)
  rw [coeffs_congr_key3 (map_key3_flat dss Js hJs), coeffs_congr_key3 (map_key3_flat dss Js hJs)]
  change coeffs (globalSlots Ls (List.finRange c)) (FreeAlgebra.lift ℂ (gensG dss i) b u)
      (blockDiagGL (sz dss) fun j => κ j) =
    coeffs (globalSlots Ls (List.finRange c)) (fun g => r * (u : _ → ℂ) g)
      (blockDiagGL (sz dss) fun j => κ j)
  rw [coeffs_const_mul, coeffs_globalSlots hu (fun a j => continuous_of_mem_dualSpace (v a j).2) Ls hκ,
    coeffs_globalSlots hu' (fun a j => continuous_of_mem_dualSpace ((Function.update (v a) i (w a)) j).2)
      Ls hκ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_apply_update (fun j (f : DualSpace (sz dss j) (cl dss j)) =>
      coeffs (Ls j) f (κ j)) (v a) i (w a),
    coeffs_eq_mul_of_sub_mem (realRank_cl dss i) (hw a) (hJs i) (allowed_split hJs hall i) (hκ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Finset.erase_eq, mul_assoc, mul_left_comm (C a) r, Ls]

/-- The leading pairing with zero as its dual argument is zero. -/
theorem theta_zero_dual (h : Langlands.GeneralLinear (∑ j, s j) ℝ → ℂ) :
    theta (sz := s) (slots ds (∑ j, s j)) 0 h = 0 := by
  simp [theta, psi, coeffs_zero_fun]

end Langlands.Archimedean.RealLanglandsDominance
