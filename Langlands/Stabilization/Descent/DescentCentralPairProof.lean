import Langlands.Stabilization.Descent.DescentCentralPair

/-! # A local homomorphism from a central covering -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy

universe u

namespace DescentCover

variable {Γ S G : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group G]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] {D : CoeffComplex Γ}
  (P : DescentCover D S G)

private def Presents (z : D.C) (y : S) (t : D.cycles) : Prop :=
  t.val.1 = 1 ∧ t.val.2.2 = z ∧
    ∀ σ : Γ, P.b (t.val.2.1 σ) = y * (σ • y)⁻¹

private theorem commB (a : D.B) (y : S) : y * P.b a = P.b a * y :=
  Subgroup.mem_center_iff.mp (P.centralB (show P.b a ∈ P.b.range from ⟨a, rfl⟩)) y

private theorem commC (a : D.C) (y : G) : y * P.c a = P.c a * y :=
  Subgroup.mem_center_iff.mp (P.centralC (show P.c a ∈ P.c.range from ⟨a, rfl⟩)) y

private theorem exists_presents {g : fixedGroup Γ G} {z : D.C} {y : S}
    (h : P.c z * P.π y = g.val) : ∃ t : D.cycles, P.Presents z y t := by
  have hδ (σ : Γ) : P.π (y * (σ • y)⁻¹) = P.c (D.γ σ z / z) := by
    have e : P.c (D.γ σ z) * P.π (σ • y) = P.c z * P.π y := by
      rw [P.actC, P.equivariant, ← smul_mul', h]
      exact g.property σ
    rw [map_mul, map_inv, map_div, div_eq_mul_inv]
    rw [← mul_left_cancel_iff (a := P.c z), ← mul_assoc, ← e,
      mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, P.commC, mul_assoc,
      mul_inv_cancel, mul_one]
  have hr (σ : Γ) : y * (σ • y)⁻¹ ∈ P.b.range :=
    P.preimage _ ⟨_, (hδ σ).symm⟩
  choose f hf using hr
  have hl : IsLocallyConstant f := by
    apply IsLocallyConstant.desc f P.b _ P.injB
    have he : P.b ∘ f = fun σ : Γ => y * (σ • y)⁻¹ := funext hf
    rw [he]
    exact (P.discrete y).comp (fun x => y * x⁻¹)
  have hc : D.IsCycle (1, f, z) := by
    refine ⟨IsLocallyConstant.one, hl, ?_, ?_, ?_⟩
    · simp
    · intro σ τ
      change D.β σ (f τ) * f σ = D.f 1 * f (σ * τ)
      rw [map_one, one_mul, mul_comm]
      apply P.injB
      rw [map_mul, P.actB, hf, hf, hf, smul_mul', smul_inv', mul_smul]
      group
    · intro σ
      change D.γ σ z = D.g (f σ) * z
      apply P.injC
      rw [map_mul, ← P.square, hf, hδ, ← map_mul, div_mul_cancel]
  exact ⟨⟨_, hc⟩, rfl, rfl, hf⟩

private theorem mul_presents {z w : D.C} {y x : S} {t s : D.cycles}
    (ht : P.Presents z y t) (hs : P.Presents w x s) :
    P.Presents (z * w) (y * x) (t * s) := by
  refine ⟨?_, ?_, fun σ => ?_⟩
  · change t.val.1 * s.val.1 = 1
    rw [ht.1, hs.1, one_mul]
  · change t.val.2.2 * s.val.2.2 = _
    rw [ht.2.1, hs.2.1]
  · change P.b (t.val.2.1 σ * s.val.2.1 σ) = _
    rw [map_mul, ht.2.2, mul_assoc, P.commB, hs.2.2, smul_mul', mul_inv_rev]
    group

private theorem compare_presents {z w : D.C} {y x : S} {t s : D.cycles}
    (h : P.c z * P.π y = P.c w * P.π x)
    (ht : P.Presents z y t) (hs : P.Presents w x s) :
    D.classOf t = D.classOf s := by
  obtain ⟨r, hr⟩ : x * y⁻¹ ∈ P.b.range := by
    apply P.preimage
    refine ⟨w⁻¹ * z, ?_⟩
    rw [map_mul, map_inv, map_mul, map_inv]
    calc
      _ = (P.c w)⁻¹ * (P.c z * P.π y) * (P.π y)⁻¹ := by group
      _ = _ := by rw [h]; group
  have hx : x = P.b r * y := by rw [hr, inv_mul_cancel_right]
  have hz : z = w * D.g r := by
    apply P.injC
    rw [hx, map_mul, P.square, ← mul_assoc] at h
    rw [map_mul]
    exact mul_right_cancel h
  rw [← div_eq_one, ← map_div]
  apply (QuotientGroup.eq_one_iff _).mpr
  change (t / s).val ∈ D.boundary.range
  refine ⟨(1, r), ?_⟩
  apply Prod.ext
  · change (D.boundary (1,r)).1 = t.val.1 / s.val.1
    funext p
    simp [CoeffComplex.boundary, ht.1, hs.1]
  apply Prod.ext
  · funext σ
    change D.f 1 * D.β σ r / r = t.val.2.1 σ / s.val.2.1 σ
    rw [map_one, one_mul]
    apply P.injB
    rw [map_div, map_div, ht.2.2, hs.2.2, hx, smul_mul', ← P.actB, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc, ← mul_assoc, P.commB]
    group
  · change D.g r = t.val.2.2 / s.val.2.2
    rw [ht.2.1, hs.2.1, hz, mul_comm, mul_div_cancel_right]

private theorem pair_iff {z w : D.C} {y x : S} {g : fixedGroup Γ G}
    (h : P.c z * P.π y = P.c w * P.π x * g.val) :
    P.c (z / w) * P.π (x⁻¹ * y) = g.val ∧
    ∀ t, P.IsPair z w y x t ↔ P.Presents (z / w) (x⁻¹ * y) t := by
  have e : P.c (z / w) * P.π (x⁻¹ * y) = g.val := by
    apply mul_left_cancel (a := P.c w * P.π x)
    rw [← h, ← mul_assoc, mul_assoc (P.c w), P.commC, ← mul_assoc,
      ← map_mul, mul_div_cancel, mul_assoc, ← map_mul, mul_inv_cancel_left]
  obtain ⟨s, hs⟩ := P.exists_presents (g := g) e
  refine ⟨e, fun t => ?_⟩
  have eq (σ : Γ) :
      σ • x * x⁻¹ * y * (σ • y)⁻¹ = x⁻¹ * y * (σ • (x⁻¹ * y))⁻¹ := by
    calc
      _ = σ • x * (x⁻¹ * y * (σ • (x⁻¹ * y))⁻¹) * (σ • x)⁻¹ := by
        rw [smul_mul', smul_inv']
        group
      _ = _ := by rw [← hs.2.2, P.commB, mul_inv_cancel_right]
  simp only [IsPair, Presents, eq]

end DescentCover

/-- The formula for the local class in the second component of VII.7.6. -/
theorem descentCentralPair : DescentCentralPairStatement.{u} := by
  intro Γ _ _ D _ S G _ _ _ _ P
  choose z y h using fun g : fixedGroup Γ G => P.factors g.val
  choose t ht using fun g => P.exists_presents (g := g) (h g)
  have hm (a b : fixedGroup Γ G) : D.classOf (t (a * b)) = D.classOf (t a) * D.classOf (t b) := by
    rw [← map_mul]
    refine P.compare_presents ?_ (ht _) (P.mul_presents (ht a) (ht b))
    rw [h, map_mul, map_mul]
    change a.val * b.val = _
    rw [← h a, ← h b, ← mul_assoc, mul_assoc (P.c (z a)), P.commC]
    simp only [mul_assoc]
  let ab : fixedGroup Γ G →* D.H0 :=
    { toFun := fun g => D.classOf (t g)
      map_one' := by
        have h1 := hm 1 1
        rw [one_mul] at h1
        exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
      map_mul' := hm }
  refine ⟨ab, ?_, ?_⟩
  · intro g v w a b he
    obtain ⟨e, hiff⟩ := P.pair_iff (g := g) he
    obtain ⟨s, hs⟩ := P.exists_presents (g := g) e
    exact ⟨⟨s, (hiff s).mpr hs⟩, fun r hr =>
      P.compare_presents (e.trans (h g).symm) ((hiff r).mp hr) (ht g)⟩
  · intro f hf
    apply MonoidHom.ext
    intro g
    have he : P.c (z g) * P.π (y g) = P.c 1 * P.π 1 * g.val := by simp [h]
    have hp : P.IsPair (z g) 1 (y g) 1 (t g) := by
      rw [(P.pair_iff (g := g) he).2]
      simpa using ht g
    exact ((hf g _ _ _ _ he).2 (t g) hp).symm

end Langlands.Stabilization.Descent
