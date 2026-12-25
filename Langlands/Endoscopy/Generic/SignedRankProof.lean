import Langlands.Endoscopy.Generic.SignedRank
import Langlands.Endoscopy.Generic.SignedShiftProof
import Langlands.Endoscopy.Generic.SignedTraceProof
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed

/-! # Comparing the shift centralizer with nearby centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter Module SplitBC.Principal
open scoped _root_.Topology _root_.Matrix.Norms.Operator
namespace SignedRank

variable {F : Type} [NontriviallyNormedField F]
  {T : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]

private theorem pencil {V : Type} [AddCommGroup V] [Module F V]
    (A B : T →ₗ[F] V) (D : F → T →ₗ[F] V) (h : ∀ t x, D t x = A x + t • B x)
    (hl : ∀ᶠ t in 𝓝 (0 : F), finrank F (LinearMap.ker A) ≤ finrank F (LinearMap.ker (D t))) :
    finrank F (LinearMap.range B) ≤ finrank F (LinearMap.range A) := by
  let U := LinearMap.range B
  obtain ⟨s,hs⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have hps (v : U) : p (B (s v)) = v := by
    have he : B (s v) = U.subtype v := congrArg Subtype.val (LinearMap.congr_fun hs v)
    rw [he]
    exact LinearMap.congr_fun hp v
  let L : Module.End F U := -(p.comp (A.comp s))
  have hne : ∀ᶠ t in 𝓝[≠] (0 : F), ¬L.HasEigenvalue t :=
    (nhdsNE_le_cofinite _ : 𝓝[≠] (0 : F) ≤ cofinite) L.finite_hasEigenvalue.compl_mem_cofinite
  obtain ⟨t,ht,ht'⟩ := (hne.and (hl.filter_mono nhdsWithin_le_nhds)).exists
  have hinj : Function.Injective ((D t).rangeRestrict.comp s) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    apply ht
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn⟩
    have he : D t (s v) = 0 := congrArg Subtype.val hv
    rw [h] at he
    have he' := congrArg p he
    rw [map_add,map_smul,hps,map_zero] at he'
    exact neg_eq_of_add_eq_zero_right he'
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have ha := A.finrank_range_add_finrank_ker
  have hd := (D t).finrank_range_add_finrank_ker
  omega

variable {E : Type} [NontriviallyNormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] [CharZero F] [CompleteSpace F]

private theorem extend {n : ℕ} (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
    (Z Y M : Matrix (Fin n) (Fin n) E) (hZ : Shift Z)
    (hsk : ∀ t : F, signedAdjoint σ n (Z + t • Y) = -(Z + t • Y))
    (hM : signedAdjoint σ n M = -M) (hc : M * Z = Z * M) :
    ∃ v : F → Matrix (Fin n) (Fin n) E, Continuous v ∧ v 0 = M ∧
      ∀ t, signedAdjoint σ n (v t) = -v t ∧ (Z + t • Y) * v t = v t * (Z + t • Y) := by
  let N := Matrix (Fin n) (Fin n) E
  let _ : FiniteDimensional F N := FiniteDimensional.trans F E N
  obtain ⟨a,ha⟩ := commute_poly hZ M hc
  let S := signedAdjoint σ n
  obtain ⟨-,hm,hI,-⟩ := signedTrace σ hσ n
  let X := fun t : F => Z + t • Y
  let P := fun t => ∑ j : Fin n, a j • X t ^ j.val
  have hp : Continuous P := by
    unfold P X
    fun_prop
  have hS : Continuous S := S.continuous_of_finiteDimensional
  refine ⟨fun t => (2 : F)⁻¹ • (P t - S (P t)),
    (continuous_const (y := (2 : F)⁻¹)).smul (hp.sub (hS.comp hp)),?_,?_⟩
  · have hp0 : P 0 = M := by simpa only [P,X,zero_smul,add_zero] using ha.symm
    change (2 : F)⁻¹ • (P 0 - S (P 0)) = M
    rw [hp0,show S M = -M from hM,sub_neg_eq_add,← two_smul F,inv_smul_smul₀ two_ne_zero]
  intro t
  have hcomm : X t * P t = P t * X t := by
    unfold P
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← pow_succ, ← pow_succ']
  have hs : X t * S (P t) = S (P t) * X t := by
    have he := congrArg S hcomm.symm
    rw [hm,hm,hsk,neg_mul,mul_neg,neg_inj] at he
    exact he
  constructor
  · rw [map_smul,map_sub,hI,← neg_sub,smul_neg]
  · change X t * ((2 : F)⁻¹ • (P t - S (P t))) = _ * X t
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,hcomm,hs]

end SignedRank

open SignedRank in
set_option maxHeartbeats 1000000 in
theorem signedRank : SignedRankStatement := by
  intro F E _ _ _ _ _ _ T _ _ _ σ hσ n i z hi hr hz y
  let d := fun x => (LinearMap.mulLeft F (i x) - LinearMap.mulRight F (i x)).comp i
  let D := fun t : F => d (z + t • y)
  apply pencil (d z) (d y) D
  · intro t x
    change i (z + t • y) * i x - i x * i (z + t • y) =
      i z * i x - i x * i z + t • (i y * i x - i x * i y)
    rw [map_add,map_smul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  have hZ : Shift (i z) := by rw [hz]; intro j k; simp [oppositeUnitShift]
  have hsk (t : F) : signedAdjoint σ (n+1) (i z + t • i y) = -(i z + t • i y) :=
    (hr _).mp ⟨z + t • y,by rw [map_add,map_smul]⟩
  let K := LinearMap.ker (d z)
  let b := Module.finBasis F K
  let j := i.comp K.subtype
  have hc (l) : j (b l) * i z = i z * j (b l) :=
    (sub_eq_zero.mp (LinearMap.mem_ker.mp (b l).property)).symm
  choose v hv hv0 hvs using fun l => extend σ hσ (i z) (i y) (j (b l)) hZ hsk
    ((hr _).mp ⟨_,rfl⟩) (hc l)
  have ht : Tendsto (fun t l => v l t) (𝓝 0) (𝓝 (j ∘ b)) := by
    apply tendsto_pi_nhds.mpr
    intro l
    rw [Function.comp_apply,← hv0]
    exact (hv l).tendsto _
  have hli := b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr (hi.comp K.subtype_injective))
  filter_upwards [ht.eventually hli.eventually] with t h
  have hmem (l) : ∃ w : LinearMap.ker (D t), i w.val = v l t := by
    obtain ⟨w,hw⟩ := (hr _).mpr (hvs l t).1
    refine ⟨⟨w,?_⟩,hw⟩
    change i (z + t • y) * i w - i w * i (z + t • y) = 0
    rw [map_add,map_smul,hw,(hvs l t).2,sub_self]
  choose w hw using hmem
  have hw' : LinearIndependent F w := by
    apply LinearIndependent.of_comp (i.comp (LinearMap.ker (D t)).subtype)
    simpa only [Function.comp_def,LinearMap.comp_apply,Submodule.subtype_apply,hw] using h
  simpa only [Fintype.card_fin] using hw'.fintype_card_le_finrank

end Langlands.Endoscopy.Generic
