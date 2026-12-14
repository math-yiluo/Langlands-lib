import Langlands.Covering.KazhdanPatterson.KPCompressedFactorTraceStatement
import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.Representation.Archimedean.UnitaryCommutant

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

namespace CompressedFactor

variable {H G : Type} [Group H] [Group G]
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {σ : H →* (E →L[ℂ] E)} {π : G →* (E →L[ℂ] E)} {τ : H →* (F →L[ℂ] F)}

-- The translates of any nonzero occurrence separate bounded operators.
private theorem eq_zero_of_translates (hc : ∀ h g, Commute (σ h) (π g))
    (hi : ∀ N : Submodule ℂ E, IsClosed (N : Set E) → (∀ g, ∀ x ∈ N, π g x ∈ N) →
      (∀ h, ∀ x ∈ N, σ h x ∈ N) → N = ⊥ ∨ N = ⊤)
    {j : F →L[ℂ] E} (hn : j ≠ 0) (hj : ∀ h x, j (τ h x) = σ h (j x))
    (D : E →L[ℂ] E) (hd : ∀ g x, D (π g (j x)) = 0) : D = 0 := by
  let N := ⨅ h, ⨅ g, LinearMap.ker (D ∘L π g ∘L σ h).toLinearMap
  have hm (x : E) : x ∈ N ↔ ∀ h g, D (π g (σ h x)) = 0 := by
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
  have hclosed : IsClosed (N : Set E) := by
    simp only [N, Submodule.coe_iInf]
    exact isClosed_iInter fun h => isClosed_iInter fun g => (D ∘L π g ∘L σ h).isClosed_ker
  have hp : ∀ a, ∀ x ∈ N, π a x ∈ N := by
    intro a x hx
    refine (hm _).mpr fun h g => ?_
    have he : σ h (π a x) = π a (σ h x) := DFunLike.congr_fun (hc h a).eq x
    rw [he]
    simpa only [map_mul, mul_apply_eq_comp] using (hm x).mp hx h (g * a)
  have hs : ∀ a, ∀ x ∈ N, σ a x ∈ N := by
    intro a x hx
    refine (hm _).mpr fun h g => ?_
    simpa only [map_mul, mul_apply_eq_comp] using (hm x).mp hx (h * a) g
  rcases hi N hclosed hp hs with h | h
  · exfalso
    apply hn
    ext1 x
    have hx : j x ∈ N := (hm _).mpr fun a g => by rw [← hj, hd]
    rwa [h, Submodule.mem_bot] at hx
  · ext1 x
    have he := (hm x).mp (by rw [h]; trivial) 1 1
    simpa using he

variable [CompleteSpace E] [CompleteSpace F]

private theorem left_inverse (hσ : ∀ h x y, ⟪σ h x, σ h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hτ : ∀ h x y, ⟪τ h x, τ h y⟫_ℂ = ⟪x, y⟫_ℂ) (hirr : IsTopologicallyIrreducible τ)
    {T : F →L[ℂ] E} (ht : T ≠ 0) (he : ∀ h x, T (τ h x) = σ h (T x)) :
    ∃ L : E →L[ℂ] F, ∀ x, L (T x) = x := by
  have hadj (h : H) (x : E) : T.adjoint (σ h x) = τ h (T.adjoint x) :=
    adjoint_mem_boundedIntertwiners τ σ hτ hσ ⟨T, he⟩ h x
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute τ hτ hirr (T.adjoint ∘L T)
    (fun h => ContinuousLinearMap.ext fun x => by
      change T.adjoint (T (τ h x)) = τ h (T.adjoint (T x))
      rw [he, hadj])
  have hn : c ≠ 0 := by
    intro hz
    have ht' := T.norm_adjoint_comp_self
    rw [hc, hz, zero_smul, norm_zero] at ht'
    exact ht (norm_eq_zero.mp (mul_self_eq_zero.mp ht'.symm))
  refine ⟨c⁻¹ • T.adjoint, fun x => ?_⟩
  change c⁻¹ • (T.adjoint ∘L T) x = x
  rw [hc, smul_apply, inv_smul_smul₀ hn]; rfl

end CompressedFactor

open CompressedFactor

/-- The archimedean trace is independent of the finite idempotent used to
realize a copy of the archimedean representation. -/
theorem kpCompressedFactorTrace : KPCompressedFactorTraceStatement := by
  intro H G _ _ E F _ _ _ _ _ _ σ π τ hσ hτ hirr hc hi j hn hj Q hq hQQ hcomm hs X Y hx hxq hxy hy
  obtain ⟨b, hb⟩ : ∃ b, Q ∘L π b ∘L j ≠ 0 := by
    by_contra! h
    exact hq (eq_zero_of_translates hc hi hn hj Q (fun g x => DFunLike.congr_fun (h g) x))
  let T := Q ∘L π b ∘L j
  have hQT (x : F) : Q (T x) = T x := DFunLike.congr_fun hQQ (π b (j x))
  have ht (h : H) (x : F) : T (τ h x) = σ h (T x) := by
    change Q (π b (j (τ h x))) = σ h (Q (π b (j x)))
    rw [hj, show π b (σ h (j x)) = σ h (π b (j x)) from DFunLike.congr_fun (hc h b).eq.symm _]
    exact DFunLike.congr_fun (hcomm h).eq _
  obtain ⟨L, hl⟩ := left_inverse hσ hτ hirr hb ht
  have htl : T ∘L L ∘L Q = Q := by
    apply sub_eq_zero.mp
    refine eq_zero_of_translates hc hi hb ht _ (fun g x => ?_)
    obtain ⟨c, h⟩ := hs g
    have he : Q (π g (T x)) = c • T x := DFunLike.congr_fun h (π b (j x))
    change T (L (Q (π g (T x)))) - Q (π g (T x)) = 0
    rw [he, map_smul, hl, map_smul, sub_self]
  have hxt : X ∘L T = T ∘L Y := by
    ext1 x
    change X (Q (π b (j x))) = Q (π b (j (Y x)))
    rw [show X (Q (π b (j x))) = Q (X (π b (j x))) from DFunLike.congr_fun hxq.eq _,
      show X (π b (j x)) = π b (X (j x)) from DFunLike.congr_fun (hx b).eq _,
      show X (j x) = j (Y x) from DFunLike.congr_fun hxy x]
  have hfac (B : E →L[ℂ] E) (hB : Q ∘L B = B) : X ∘L B = (T ∘L Y) ∘L (L ∘L B) := by
    have htb : T ∘L L ∘L B = B := by
      calc
        _ = T ∘L L ∘L Q ∘L B := by rw [hB]
        _ = (T ∘L L ∘L Q) ∘L B := rfl
        _ = B := by rw [htl, hB]
    rw [← hxt, ContinuousLinearMap.comp_assoc, htb]
  constructor
  · intro B hB
    rw [hfac B hB]
    exact (operatorTraceCyclicity F E Y T (L ∘L B) hy).1
  · have hlt : (L ∘L Q) ∘L T = ContinuousLinearMap.id ℂ F := by
      ext1 x
      change L (Q (T x)) = x
      rw [hQT, hl]
    rw [hfac Q hQQ, (operatorTraceCyclicity F E Y T (L ∘L Q) hy).2.2, hlt,
      ContinuousLinearMap.comp_id]

end Langlands.KazhdanPatterson
