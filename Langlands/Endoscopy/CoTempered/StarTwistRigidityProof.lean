import Langlands.Endoscopy.CoTempered.StarTwistRigidity
import Langlands.Endoscopy.Parameter.WeilSpectrumProof
import Langlands.Endoscopy.Parameter.BlockGammaProof
import Langlands.Endoscopy.Parameter.NormalizedGamma
import Langlands.Automorphic.Unramified.MatrixTraceGeneratingSeriesProof
import Langlands.Cohomology.Weights.PowerSums
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Langlands.Endoscopy.CoTempered.InitialWeightsProof

/-! # Frobenius spectra of multiples of irreducible Weil characters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Parameter Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical Matrix
universe u

namespace StarBoundedCharacter
variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem underlying (b : IrreducibleBasis.{u,0} G) :
    underlyingClass G b = classOf (representative b) := by
  unfold Langlands.VirtualRepresentation.Weil.underlyingClass
  rw [← Quotient.out_eq b.2.val]
  rfl

theorem trace_twist (χ : G →ₜ* ℂˣ) (b : IrreducibleBasis.{u,0} G) (w : G) :
    traceFunction (representative (twistBasisEquiv χ b)) w =
      (χ w : ℂ) * traceFunction (representative b) w := by
  have h := underlying (twistBasisEquiv χ b)
  rw [underlyingClass_twistBasisEquiv, underlying, twistClass_classOf] at h
  obtain ⟨e⟩ := (classOf_eq_iff _ _).mp h
  rw [← traceFunction_eq_of_equiv e]
  change LinearMap.trace ℂ _ ((χ w : ℂ) • (representative b).representation w) = _
  rw [map_smul, smul_eq_mul]
  rfl

omit [TopologicalSpace G] in
private theorem unit {n : ℕ+} (r : G →* ComplexGL n) (hr : BoundedOnWeil r) (w : G)
    {z : ℂ} (hz : z ∈ (r w).val.charpoly.roots) : ‖z‖ = 1 := by
  obtain ⟨h,hh⟩ := WeilSpectrumProof.exists_core_of_isCompact.{0} r hr
  apply WeilSpectrumProof.norm_eq_one_of_hasEigenvalue h _ (hh w)
  have he : Module.End.HasEigenvalue (Matrix.toLin' (r w).val) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  exact Module.End.hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨ULift.up v, Module.End.mem_eigenspace_iff.mpr (congrArg ULift.up hv.apply_eq_smul),
      fun heq => hv.2 (congrArg ULift.down heq)⟩)

private def roots {n : ℕ+} (A : ComplexGL n) (k : ℕ+) (z : ℂˣ) : Multiset ℂ :=
  k.val • (A.val.charpoly.roots.map fun a => (z : ℂ) * a)

private theorem mem {n : ℕ+} (A : ComplexGL n) (k : ℕ+) (z : ℂˣ) (v : ℂ) :
    v ∈ roots A k z ↔ ∃ a ∈ A.val.charpoly.roots, (z : ℂ) * a = v := by
  simp [roots,Multiset.mem_nsmul, k.pos.ne']

private theorem nz {n : ℕ+} (A : ComplexGL n) (k : ℕ+) (z : ℂˣ) : 0 ∉ roots A k z := by
  intro h
  obtain ⟨a,ha,hz⟩ := (mem A k z _).mp h
  obtain rfl := (mul_eq_zero.mp hz).resolve_left z.ne_zero
  exact A.det_ne_zero ((Matrix.det_eq_prod_roots_charpoly _).trans (Multiset.prod_eq_zero ha))

private theorem powers {n : ℕ+} (A : ComplexGL n) (k : ℕ+) (z : ℂˣ) (m : ℕ) :
    ((roots A k z).map fun v => v ^ m).sum =
      (k.val : ℂ) * ((z : ℂ) ^ m * Matrix.trace (A.val ^ m)) := by
  rw [Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow]
  simp only [roots,Multiset.map_nsmul,Multiset.map_map,Function.comp_def,mul_pow,
    Multiset.sum_nsmul,nsmul_eq_mul]
  congr 1
  generalize A.val.charpoly.roots = L
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a l ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,mul_add]

private theorem norm {b c : IrreducibleBasis.{u,0} G}
    (hb : StarBoundedCharacter b) (hc : StarBoundedCharacter c) (χ ξ : G →ₜ* ℂˣ)
    (he : twistBasisEquiv χ b = twistBasisEquiv ξ c) (w : G) : ‖(χ w : ℂ)‖ = ‖(ξ w : ℂ)‖ := by
  obtain ⟨n,k,r,hr,htr⟩ := hb
  obtain ⟨l,t,s,hs,hts⟩ := hc
  have eq : roots (r w) t (χ w) = roots (s w) k (ξ w) := by
    apply Cohomology.Weights.multiset_eq_of_eventual_powerSums_eq (N := 0) (nz _ _ _) (nz _ _ _)
    intro m _
    have h := congrArg (fun a => traceFunction (representative a) (w ^ m)) he
    simp only [trace_twist,map_pow,Units.val_pow_eq_pow_val] at h
    rw [powers,powers,← Units.val_pow_eq_pow_val (r w),← Units.val_pow_eq_pow_val (s w),
      ← map_pow r,← map_pow s,htr,hts]
    linear_combination (t.val : ℂ) * k.val * h
  have nonempty : (r w).val.charpoly.roots ≠ 0 := by
    intro e
    have h := (IsAlgClosed.splits (r w).val.charpoly).natDegree_eq_card_roots
    rw [e,Multiset.card_zero,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at h
    exact n.pos.ne' h
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero nonempty
  have hm := (mem (r w) t (χ w) _).mpr ⟨a,ha,rfl⟩
  rw [eq] at hm
  obtain ⟨d,hd,e⟩ := (mem _ _ _ _).mp hm
  simpa only [norm_mul,unit r hr w ha,unit s hs w hd,mul_one] using congrArg Norm.norm e.symm

end StarBoundedCharacter

open private InitialWeights.power from
  Langlands.Endoscopy.CoTempered.InitialWeightsProof

theorem starTwistRigidity : StarTwistRigidityStatement.{u} := by
  intro p _ F E b c hb hc i k he
  have h := StarBoundedCharacter.norm hb hc _ _ he (parameterFrobenius F E).val
  rw [InitialWeights.power, InitialWeights.power] at h
  have hq : 1 < residueCardinality F E := by
    change (1 : ℝ) < ((fieldData F E).residueCardinality : ℝ)
    exact_mod_cast (fieldData F E).residueCardinality_gt_one
  have hs : 1 < Real.sqrt (residueCardinality F E) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hq
  have hik := (zpow_right_strictMono₀ hs).injective h
  subst k
  exact ⟨(twistBasisEquiv _).injective he, rfl⟩

end Langlands.Endoscopy.CoTempered
