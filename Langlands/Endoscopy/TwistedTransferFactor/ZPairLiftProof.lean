import Langlands.Endoscopy.TwistedTransferFactor.ZPairLift
import Langlands.Endoscopy.TwistedTransferFactor.ZPairMapProof

namespace Langlands.Endoscopy.TwistedTransferFactor

open Topology groupCohomology

private theorem descend {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] {p : X → Y} (hp : IsQuotientMap p) (f : X → T) (hf : Continuous f)
    (h : ∀ x y, p x = p y → f x = f y) : ∃ g : Y → T, Continuous g ∧ ∀ x, g (p x) = f x := by
  choose s hs using hp.surjective
  have e (x : X) : f (s (p x)) = f x := h _ _ (hs _)
  exact ⟨f ∘ s, hp.continuous_iff.mpr ((show (f ∘ s) ∘ p = f from funext e).symm ▸ hf), e⟩

private theorem liftCocycle {W V D : Type*} [Group W] [CommGroup V] [CommGroup D]
    [TopologicalSpace W] [TopologicalSpace V] [TopologicalSpace D] [IsTopologicalGroup V]
    [MulDistribMulAction W V] [MulDistribMulAction W D] [ContinuousSMul W V]
    (π : V →* D) (hs : Function.Surjective π) (he : ∀ (t : W) v, π (t • v) = t • π v)
    (h : SurjectiveOnH1 W π) (f : W → D) (hf : Continuous f) (hc : IsMulCocycle₁ f) :
    ∃ g : W → V, Continuous g ∧ IsMulCocycle₁ g ∧ ∀ t, π (g t) = f t := by
  obtain ⟨g, d, hg, hcg, e⟩ := h f hf hc
  obtain ⟨v, rfl⟩ := hs d
  refine ⟨fun t ↦ g t * (t • v / v), hg.mul ((continuous_id.smul continuous_const).div'
    continuous_const), ?_, ?_⟩
  · intro x y
    dsimp only
    rw [hcg, mul_smul, smul_mul', smul_div']
    simp only [div_eq_mul_inv]
    simp [mul_assoc, mul_left_comm, mul_comm]
  · intro t
    rw [map_mul, map_div, he, e]

private theorem extendPinned {W E B : Type*} [Group W] [Group E] [Group B]
    [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [IsTopologicalGroup B]
    (p : E →* W) (q : B →* W) (hp : Continuous p) (hq : Continuous q)
    (i : p.ker →* B) (hi : IsClosedEmbedding i) (hqi : ∀ h, q (i h) = 1)
    (c : W →* E) (hc : Continuous c) (hpc : ∀ t, p (c t) = t)
    (P : Subgroup E) (hP : IsQuotientMap (fun z : P ↦ p z))
    (e : P →* B) (he : Continuous e) (hqe : ∀ z : P, q (e z) = p z)
    (hei : ∀ (z : P) (hz : p z = 1), e z = i ⟨z.val, hz⟩)
    (hec : ∀ (z : P) (h k : p.ker), z.val * h.val = k.val * z.val → e z * i h = i k * e z) :
    ∃ ξ : E →* B, IsZPairMap p q i ξ ∧ IsClosedEmbedding ξ := by
  let r : P → p.ker := fun z ↦ ⟨c (p z) / z.val, p.div_mem_ker_iff.mpr (hpc _)⟩
  have hr : Continuous r := ((hc.comp hP.continuous).div' continuous_subtype_val).subtype_mk _
  have const (z y : P) (h : p z = p y) : i (r z) * e z = i (r y) * e y := by
    have h₁ : p (z / y).val = 1 := p.div_mem_ker_iff.mpr h
    have h₂ : r z * ⟨(z / y).val, h₁⟩ = r y := by
      apply Subtype.ext
      change c (p z) / z.val * (z.val / y.val) = c (p y) / y.val
      rw [h, div_mul_div_cancel]
    rw [← h₂, map_mul, ← hei, map_div, mul_assoc, div_mul_cancel]
  obtain ⟨d, hd, hd'⟩ := descend hP (fun z ↦ i (r z) * e z) ((hi.continuous.comp hr).mul he) const
  change ∀ z : P, d (p z) = i (r z) * e z at hd'
  have dm (t w : W) : d (t * w) = d t * d w := by
    obtain ⟨z, rfl⟩ := hP.surjective t
    obtain ⟨y, rfl⟩ := hP.surjective w
    change d (p z * p y) = d (p z) * d (p y)
    have hk : z.val * (r y).val = ((r z)⁻¹ * r (z * y)).val * z.val := by
      change z.val * (c (p y) / y.val) = (c (p z) / z.val)⁻¹ *
        (c (p (z.val * y.val)) / (z.val * y.val)) * z.val
      rw [map_mul, map_mul]
      simp only [div_eq_mul_inv]
      group
    have eq := hec _ _ _ hk
    rw [map_mul, map_inv] at eq
    rw [← map_mul, ← Subgroup.coe_mul, hd', hd', hd', map_mul, mul_assoc (i (r z)),
      ← mul_assoc (e z), eq]
    group
  have hd₀ : IsCompatibleSection p q i c (MonoidHom.mk' d dm) := by
    refine ⟨hd, ?_, ?_⟩
    · intro t
      obtain ⟨z, rfl⟩ := hP.surjective t
      change q (d (p z)) = p z
      rw [hd', map_mul, hqi, one_mul, hqe]
    · intro t h k hconj
      obtain ⟨z, rfl⟩ := hP.surjective t
      change c (p z) * h.val = k.val * c (p z) at hconj
      have hk : z.val * h.val = ((r z)⁻¹ * k * r z).val * z.val := by
        change z.val * h.val = (c (p z) / z.val)⁻¹ * k.val * (c (p z) / z.val) * z.val
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        rw [mul_assoc _ _ z.val, mul_assoc _ _ z.val, inv_mul_cancel, mul_one,
          mul_assoc, ← hconj]
        group
      have eq := hec _ _ _ hk
      rw [map_mul, map_mul, map_inv] at eq
      change d (p z) * i h = i k * d (p z)
      rw [hd', mul_assoc, eq]
      group
  have pair := zPairMap.{_, _, _, 0} p q hp hq i hi hqi c hc hpc
  obtain ⟨ξ, ⟨hξ, _⟩, _⟩ := pair.1 _ hd₀
  exact ⟨ξ, hξ, (pair.2 ξ hξ).2.1⟩

/-- Correct the auxiliary cocycle by a lifted cocycle on the Weil group. -/
theorem zPairLift : ZPairLiftStatement := by
  intro W E B _ _ _ _ _ _ _ _ p q hp hq i hi hqi c hc hpc P hP s hs hqs hsc
    V D _ _ _ _ _ _ _ _ π hπ hsurj heq hH j hj hqj hjc hsj u hu huc hui
  have hconst (z y : P) (h : p z = p y) : π (u z) = π (u y) := by
    have h₁ : p (z / y).val = 1 := p.div_mem_ker_iff.mpr h
    obtain ⟨v, hv, _⟩ := hui (z / y) h₁
    have e := huc (z / y) y
    rw [div_mul_cancel, h₁, one_smul, ← hv] at e
    rw [e, map_mul, show π v = 1 from v.property, mul_one]
  obtain ⟨f, hf, hf'⟩ := descend hP (fun z ↦ π (u z)) (hπ.comp hu) hconst
  change ∀ z : P, f (p z) = π (u z) at hf'
  have fc : IsMulCocycle₁ f := by
    intro t w
    obtain ⟨z, rfl⟩ := hP.surjective t
    obtain ⟨y, rfl⟩ := hP.surjective w
    change f (p z * p y) = p z • f (p y) * f (p z)
    rw [← map_mul, ← Subgroup.coe_mul, hf', hf', hf', huc, map_mul, heq]
  obtain ⟨g, hg, gc, ge⟩ := liftCocycle π hsurj heq hH f hf fc
  let a : P → π.ker := fun z ↦ ⟨u z / g (p z), π.div_mem_ker_iff.mpr (by rw [ge, hf'])⟩
  have ha : Continuous a := (hu.div' (hg.comp hP.continuous)).subtype_mk _
  have ac (z y : P) : p z • (a y).val = ((a z)⁻¹ * a (z * y)).val := by
    change p z • (u y / g (p y)) = (u z / g (p z))⁻¹ *
      (u (z * y) / g (p (z.val * y.val)))
    rw [huc, map_mul, gc, smul_div', mul_div_mul_comm, mul_comm _ (u z / g (p z)),
      inv_mul_cancel_left]
  let e : P →* B := MonoidHom.mk' (fun z ↦ j (a z) * s (p z)) (by
    intro z y
    have eq := hsj _ _ _ (ac z y)
    rw [map_mul, map_inv] at eq
    rw [Subgroup.coe_mul, map_mul, map_mul, mul_assoc (j (a z)), ← mul_assoc (s (p z)), eq]
    group)
  refine extendPinned p q hp hq i hi hqi c hc hpc P hP e
    ((hj.comp ha).mul (hs.comp hP.continuous)) ?_ ?_ ?_
  · intro z
    change q (j (a z) * s (p z)) = _
    rw [map_mul, hqj, one_mul, hqs]
  · intro z hz
    obtain ⟨v, hv, hv'⟩ := hui z hz
    have az : a z = v := by
      apply Subtype.ext
      change u z / g (p z) = v.val
      rw [hz, map_one_of_isMulCocycle₁ gc, div_one, hv]
    change j (a z) * s (p z) = _
    rw [az, hz, map_one, mul_one, hv']
  · intro z h k eq
    change j (a z) * s (p z) * i h = i k * (j (a z) * s (p z))
    rw [mul_assoc, hsc z h k eq, ← mul_assoc, (hjc _ _).eq, mul_assoc]

end Langlands.Endoscopy.TwistedTransferFactor
