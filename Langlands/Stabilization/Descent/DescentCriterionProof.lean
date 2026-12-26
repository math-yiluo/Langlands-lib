import Langlands.Stabilization.Descent.DescentCriterion

/-! # The fixed torus correction in global descent -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy DescentInclusion

universe u v

private theorem fixed_ratio {G : Type u} [Group G] (θ : G ≃* G) (s t : G)
    (h : s * (θ s)⁻¹ = t * (θ t)⁻¹) : θ (s⁻¹ * t) = s⁻¹ * t := by
  rw [map_mul, map_inv]
  calc
    _ = s⁻¹ * (s * (θ s)⁻¹) * θ t := by group
    _ = _ := by rw [h]; group

section
variable {Γ Δ I J G H : Type u} [Group Γ] [Group Δ] [TopologicalSpace Γ]
  [TopologicalSpace Δ] [Group I] [Group J] [Group G] [Group H]
  [MulDistribMulAction Γ I] [MulDistribMulAction Δ J]
  [MulDistribMulAction Γ G] [MulDistribMulAction Δ H]
  {D : DescentInclusion Γ I G} {E : DescentInclusion Δ J H}

private theorem global_factor (θ : G ≃* G) (z y : G) (a d : Γ → G)
    (hz : z ∈ Subgroup.center G) (hI : ∀ i, θ (D.j i) = D.j i)
    (hf : ∀ t ∈ Subgroup.center G, θ t = t → t ∈ (Subgroup.center I).map D.j)
    (hy : ∀ σ, boundary Γ y σ = a σ * d σ)
    (hd : ∀ σ, ∃ i ∈ Subgroup.center I, ∃ c ∈ Subgroup.center G, d σ = D.j i * c)
    (hθ : ∀ σ, d σ * (θ (d σ))⁻¹ = (σ • z * z⁻¹) * (θ (σ • z * z⁻¹))⁻¹)
    (σ : Γ) : ∃ i ∈ Subgroup.center I, boundary Γ (z*y) σ = a σ * D.j i := by
  have hs : σ • z ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    simpa only [smul_mul', smul_inv_smul] using
      congrArg (fun w => σ • w) (Subgroup.mem_center_iff.mp hz (σ⁻¹ • t))
  have hc := (Subgroup.center G).mul_mem hz ((Subgroup.center G).inv_mem hs)
  have ht := fixed_ratio θ _ _ (hθ σ).symm
  rw [mul_inv_rev, inv_inv, Subgroup.mem_center_iff.mp hc (d σ) |>.symm] at ht
  obtain ⟨i, hi, c, hc', he⟩ := hd σ
  rw [he, mul_assoc, map_mul, hI] at ht
  obtain ⟨b, hb, hb'⟩ := hf _ ((Subgroup.center G).mul_mem hc' hc) (mul_left_cancel ht)
  refine ⟨i*b, (Subgroup.center I).mul_mem hi hb, ?_⟩
  calc
    _ = boundary Γ y σ * (z * (σ • z)⁻¹) := by
      rw [boundary, smul_mul', mul_inv_rev, ← mul_assoc, mul_assoc z y,
        ← Subgroup.mem_center_iff.mp hz (y * (σ • y)⁻¹)]
      simp only [boundary, mul_assoc]
    _ = _ := by rw [hy, he, map_mul, hb']; simp only [mul_assoc]

private theorem local_factor {r : D.Localization E} {z : G} {K : Set E.Y}
    (f : r.Factors z K) (y : G)
    (hy : r.g y = E.j f.m * f.x * f.k * f.g * f.h) :
    ∃ ξ : J, E.j ξ ∈ f.T ∧ f.θ (E.j ξ) = E.j ξ ∧ r.g z = E.j ξ * f.x⁻¹ * f.b * f.a ∧
      r.g (z*y) = E.j (f.m * ξ) * f.compact.val * (f.a * f.g * f.h) ∧
      ∀ L : Subgroup H, r.g z ∈ L → f.x ∈ L → f.b ∈ L → f.a ∈ L → E.j ξ ∈ L := by
  obtain ⟨hz, hb, ha, hx⟩ := f.torus
  have ht := f.T.mul_mem (f.T.inv_mem (f.T.mul_mem (f.T.mul_mem hb ha) (f.T.inv_mem hx))) hz
  have he := fixed_ratio _ _ _ f.relation
  obtain ⟨ξ, hξ⟩ := f.fixed _ ht he
  have hzx : r.g z = E.j ξ * (f.b * f.a * f.x⁻¹) := by
    rw [hξ, Subgroup.mem_center_iff.mp f.center]; group
  refine ⟨ξ, hξ.symm ▸ ht, ?_, ?_, ?_, ?_⟩
  · rw [hξ]; exact he
  · rw [hzx, (f.abelian _ (f.T.mul_mem hb ha) _ (f.T.inv_mem hx)).eq]
    simp only [mul_assoc]
  · rw [map_mul, hy, f.decomp, map_mul]
    calc
      _ = E.j f.m * (r.g z * f.x) * f.k * f.g * f.h := by
        rw [← mul_assoc (E.j f.m), Subgroup.mem_center_iff.mp f.center (E.j f.m)]
        simp only [mul_assoc]
      _ = E.j f.m * (E.j ξ * f.b * f.a) * f.k * f.g * f.h := by rw [hzx]; group
      _ = _ := by simp only [mul_assoc]; rw [← mul_assoc f.a f.k, f.comm.eq, mul_assoc]
  · intro L hz' hx' hb' ha'
    rw [hξ]
    exact L.mul_mem (L.inv_mem (L.mul_mem (L.mul_mem hb' ha') (L.inv_mem hx'))) hz'

private theorem boundary_local {r : D.Localization E} (y : G) (w t : H)
    (ht : t ∈ fixedGroup Δ H) (hy : r.g y = w * t) (σ : Δ) :
    r.g (boundary Γ y (r.ρ σ)) = boundary Δ w σ := by
  rw [boundary, map_mul, map_inv, r.hg, hy, smul_mul', ht σ, boundary]
  group
end

/-- The constructed element and the local choices of VII.7.7(12)–(14). -/
theorem descentCriterion : DescentCriterionStatement.{u,v} := by
  intro Γ I G S _ _ _ _ _ _ _ _ D π θ z Ysc α δ hπ hz hI hf hy ha hd hθ
  have hb (σ : Γ) : boundary Γ (π Ysc) σ = π (α σ) * π (δ σ) := by
    rw [← map_mul, ← hy, boundary, boundary, map_mul, map_inv, hπ]
  have hg := global_factor θ z (π Ysc) (fun σ => π (α σ)) (fun σ => π (δ σ))
    hz hI hf hb hd hθ
  have hmem : z * π Ysc ∈ D.Y := by
    intro σ
    obtain ⟨i, _, hi⟩ := hg σ
    rw [hi]
    exact D.j.range.mul_mem (ha σ) ⟨i, rfl⟩
  refine ⟨⟨_, hmem⟩, rfl, hg, ?_⟩
  intro W Δ J H _ _ _ _ _ _ E r K F hloc
  constructor
  · intro v
    obtain ⟨ξ, _, _, _, he, _⟩ := local_factor (F v) _ (hloc v)
    exact ⟨(F v).compact, (F v).allowed, (F v).m * ξ, _,
      (fixedGroup _ _).mul_mem (F v).rat (F v).ratH, he⟩
  · intro v j g'
    let f := F v
    obtain ⟨ξ, hξ, hfξ, hzξ, he, hL⟩ := local_factor f _ (hloc v)
    let t := f.a * f.g * f.h * (r v).g g'.val
    have ht : t ∈ fixedGroup (Δ v) (H v) := by
      refine (fixedGroup _ _).mul_mem ((fixedGroup _ _).mul_mem f.rat f.ratH) ?_
      intro σ
      rw [← (r v).hg, g'.property]
    have hm : (r v).g (D.j j * (z * π Ysc) * g'.val) =
        (E v).j ((r v).i j * f.m * ξ) * f.compact.val * t := by
      rw [map_mul, map_mul, he, ← (r v).square]
      simp only [map_mul, t, mul_assoc]
    refine ⟨ξ, hξ, hfξ, hzξ, ht, hm, boundary_local (r := r v) _ _ _ ht hm, ?_⟩
    intro L hj hz' hm' hx hb' ha'
    rw [map_mul, map_mul, (r v).square]
    exact L.mul_mem (L.mul_mem hj hm') (hL L hz' hx hb' ha')

end Langlands.Stabilization.Descent
