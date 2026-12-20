import Langlands.Endoscopy.Generic.ShelstadWall
import Langlands.Endoscopy.Generic.ShelstadProof
import Langlands.Endoscopy.Generic.SemisimpleProof

/-! # Comparing the surviving coefficient with the rank-one product -/

namespace Langlands.Endoscopy.Generic
open Langlands.Archimedean
open scoped Classical

universe u i s e g v y z j h m

private theorem prescribe {K U : Type*} [Fintype K] [AddCommGroup U] [Module ℂ U]
    (T : K → U →ₗ[ℂ] ℂ) (hT : LinearIndependent ℂ T) (f : K → ℂ) :
    ∃ x, ∀ k, T k x = f k := by
  have hi : LinearIndependent ℂ (fun k => ⇑(T k)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp hT c ?_
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hc x
  have he : LinearMap.range (LinearMap.pi T) = ⊤ := by
    apply top_unique
    rw [← span_flip_eq_top_iff_linearIndependent.mpr hi]
    exact Submodule.span_le.mpr fun _ ⟨x, hx⟩ => ⟨x, hx⟩
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp he f
  exact ⟨x, congrFun hx⟩

private theorem wall_coefficient {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℂ V]
    (D : WallModel J V) (T : J → V →ₗ[ℂ] ℂ) (a : J) (c : J → ℂ)
    (hc : D.Continues T a) (hf : D.Factors (∑ j, c j • T j)) : c a = 1 := by
  choose f h using fun b => prescribe (D.trace b) (D.independent b)
    (fun k => if k = D.base b then 1 else 0)
  have hprod (k : ∀ b, D.K b) : (∏ b, D.trace b (k b) (f b)) =
      if k = D.base then 1 else 0 := by
    split_ifs with hk
    · subst k
      simp [h]
    · obtain ⟨b, hb⟩ := Function.ne_iff.mp hk
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [h, hb])
  have hchar (j : J) : D.descend (T j) f = if j = a then 1 else 0 := by
    rw [hc.1]
    simp [hprod, hc.2]
  have hrank (b : Fin D.rank) : (∑ k,
      ((-Complex.I) * (-1) * (-Complex.I) * D.sign b k) * D.trace b k (f b)) = 1 := by
    simp [h, D.positive, Complex.I_mul_I]
  have eq := hf f
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hchar, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hrank,
    Finset.prod_const_one] using eq

/-- Recover the character of every generic index on semisimple lifts, and
use irreducible character orthogonality to identify the indices. -/
theorem shelstadWall : ShelstadWallStatement.{u,i,s,e,g,v,y,z,j,h,m} := by
  intro F _ _ _ 𝔤 _ _ M _ I G _ _ _ _ w W _ _ P J _ _ S _ _ C d R _ _ μ _
    V _ _ test T E D halg _ _ hspec hwall hex
  have hval (a : J) (ha : IsGeneric I (R a).action w.U w.χ) (s : S) : d.value a s = 1 := by
    obtain ⟨x,hx,hss⟩ := semisimple P C halg s
    obtain ⟨hc,hf⟩ := hwall x hss a ha
    rw [hspec x hss, hx] at hf
    exact wall_coefficient (D x a) T a (fun b => d.value b s) hc hf
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, (isGeneric_iff_continuousFunctional I _ w.U w.χ).mp ha, ?_, hval a ha⟩
  intro b hb
  have hb' := (isGeneric_iff_continuousFunctional I _ w.U w.χ).mpr hb
  apply d.distinct b a
  let := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr (Nat.card_pos (α := S)).ne')
  have hchar : (d.ρ b).character = (d.ρ a).character :=
    funext fun s => (hval b hb' s).trans (hval a ha s).symm
  have h := Representation.char_orthonormal (d.ρ a) (d.ρ b)
  rw [hchar, Representation.char_orthonormal] at h
  have hid : Nonempty ((d.ρ a).Equiv (d.ρ a)) := ⟨Representation.Equiv.refl _⟩
  by_contra hn
  simp [hid, hn] at h

end Langlands.Endoscopy.Generic
