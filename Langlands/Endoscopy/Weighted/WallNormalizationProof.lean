import Langlands.Endoscopy.Weighted.WallNormalization
import Langlands.Endoscopy.Weighted.GradedOrderProof
import Langlands.Endoscopy.Weighted.RankOneLimitProof
import Langlands.Endoscopy.Weighted.RootRefinementProof

/-! # Recovering the wall coefficient from symmetric orbit limits -/

open Classical Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified
open RankOne

universe t u e f v

section Orbit

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : Type u} {κ : Type} {w : Z → F → κ → F}

/-- A strictly larger exponent would kill every limit for the smaller exponent. -/
private theorem orbitOrder_le {i j : ℕ} (hi : OrbitOrder w i) (hj : OrbitOrder w j) : i ≤ j := by
  let := LocalGalois.localNormedField F
  by_contra! h
  obtain ⟨l, ⟨p, hp⟩, hl⟩ := hi
  obtain ⟨l', _, hl'⟩ := hj
  have ha : Tendsto (fun a : F => a) (𝓝[≠] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hs : Tendsto (fun a : F => a - a⁻¹) (𝓝[≠] 1) (𝓝 0) := by
    simpa only [inv_one, sub_self] using ha.sub (ha.inv₀ one_ne_zero)
  have hz := (hs.pow (i - j)).smul (hl' p)
  simp only [smul_smul, ← pow_add, Nat.sub_add_cancel h.le, zero_pow (Nat.sub_pos_of_lt h).ne',
    zero_smul] at hz
  exact hp (tendsto_nhds_unique (hl p) hz)

/-- Transport the leading vector at each radical coordinate to the orbit point. -/
private theorem orbitOrder_of_pole [Fintype κ] {n : ℕ} (D : GradedLaw F n)
    (f : κ → MvPolynomial (Fin n) F) (h : GradedOrbit D f w) {k : ℕ}
    (hP : Pole D.Δ (fun b j => MvPolynomial.eval b (f j)) k) : OrbitOrder w k := by
  let := LocalGalois.localNormedField F
  obtain ⟨z, T, hz, hT, hw⟩ := h
  obtain ⟨u, P, hu, ho, hv⟩ := hP
  let c := (2 : F) ^ k / u.eval 0
  refine ⟨fun p => T p (c • leading P k k (z p)), ?_, ?_⟩
  · obtain ⟨j, hj⟩ := ho.2.2
    obtain ⟨x, hx⟩ := GradedOrder.exists_eval_ne_zero hj
    obtain ⟨p, rfl⟩ := hz x
    have hnz : leading P k k (z p) ≠ 0 := fun he => hx (congrFun he j)
    have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) hu
    exact ⟨p, (map_ne_zero_iff (T p) (T p).injective).mpr (smul_ne_zero hc hnz)⟩
  · intro p
    have ha : Tendsto (fun a : F => a) (𝓝[≠] 1) (𝓝 1) := nhdsWithin_le_nhds
    have ht : Tendsto (fun a : F => a - 1) (𝓝[≠] 1) (𝓝 0) := by
      simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := (1 : F)))
    have hlim : Tendsto (fun a => (a - a⁻¹) ^ k • (T p).symm (w p a)) (𝓝[≠] (1 : F))
        (𝓝 (c • leading P k k (z p))) := by
      apply vectorLimit F κ n k k P ho F (𝓝[≠] (1 : F)) id (fun a => u.eval (a - 1))
        (u.eval 0) (fun a => (T p).symm (w p a)) (z p) ha self_mem_nhdsWithin
        ((u.continuous.tendsto 0).comp ht) hu
      filter_upwards [hw p] with a hpa
      obtain ⟨b, hb, hb'⟩ := hpa
      intro j
      rw [hb', LinearEquiv.symm_apply_apply, ← hb]
      exact (hv (a - 1) b j).symm
    simpa only [Function.comp_def, map_smul, LinearEquiv.apply_symm_apply] using
      ((hT p).tendsto _).comp hlim

end Orbit

/-- The symmetric orbit criterion singles out the graded pole order and determines
where the sum of the descended coefficients lies on the wall line. -/
theorem wallNormalization : WallNormalizationStatement.{t,u,e,f,v} := by
  intro F _ _ _ _ _ n D κ _ f Z w hf hw
  have ho := orbitOrder_of_pole D f hw (gradedOrder D f hf).1
  have he : ∀ k, OrbitOrder w k ↔ k = D.poleOrder f := by
    intro k
    exact ⟨fun hk => le_antisymm (orbitOrder_le hk ho) (orbitOrder_le ho hk), fun h => h.symm ▸ ho⟩
  refine ⟨he, ?_⟩
  intro L _ _ _ _ _ W _ _ A J _ _ s V _ _ ρ₀ x j y wt h hwt hy hk
  obtain ⟨B, K, _, _, R, p, q, π, Y, ρ, hρ, hp, hq, rfl⟩ := h
  have hx := ((rootRefinement.{v,e,f,e} R Y).2 ρ hρ).2 p s q π x hp hq
  obtain ⟨k, hwk, hko⟩ := hk
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
  change rootSum s (rootSum p (π ∘ ρ)) j = _
  rw [← hx.1, ← (he k).mp hko, hwk, ← ha, map_smul, smul_eq_mul, mul_div_cancel_right₀ a hwt]

end Langlands.Endoscopy.Weighted.Unramified
