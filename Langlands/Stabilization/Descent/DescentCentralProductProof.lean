import Langlands.Stabilization.Descent.DescentCentralProduct

/-! # Global origin of the discrepancy of three central pairs -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy

universe u

namespace DescentCover

private theorem cancel_factors {B S : Type u} [CommGroup B] [Group S]
    (b : B →* S) (hc : b.range ≤ Subgroup.center S)
    (a a' a'' : B) {x x' x'' : S} (h : x * x' = x'') :
    b a * x * (b a' * x') * (b a'' * x'')⁻¹ = b (a * a' / a'') := by
  have he := Subgroup.mem_center_iff.mp (hc (show b a' ∈ b.range from ⟨a', rfl⟩)) x
  rw [← h, map_div, map_mul, div_eq_mul_inv, ← mul_assoc, mul_assoc (b a), he]
  group

section Boundaries

variable {Γ S : Type u} [Group Γ] [Group S] [MulDistribMulAction Γ S]

private theorem cocycle_boundary (y : S) (σ τ : Γ) :
    boundary Γ y (σ * τ) = boundary Γ y σ * σ • boundary Γ y τ := by
  simp only [boundary, mul_smul, smul_mul', smul_inv']
  group

private theorem cocycle_defect {y y' y'' : S} (f : Γ → S)
    (hf : ∀ σ, f σ = boundary Γ y σ * boundary Γ y' σ * (boundary Γ y'' σ)⁻¹)
    (hc : ∀ σ τ, Commute (boundary Γ y σ) (boundary Γ y' τ))
    (hz : ∀ σ τ : Γ, σ • f τ ∈ Subgroup.center S) (σ τ : Γ) :
    σ • f τ * f σ = f (σ * τ) := by
  have e : Commute (σ • boundary Γ y τ) (boundary Γ y' σ) := by
    have ha : σ • boundary Γ y τ = (boundary Γ y σ)⁻¹ * boundary Γ y (σ * τ) := by
      rw [cocycle_boundary, inv_mul_cancel_left]
    rw [ha]
    exact (hc σ σ).inv_left.mul_left (hc (σ * τ) σ)
  rw [hf (σ * τ), cocycle_boundary, cocycle_boundary y', cocycle_boundary y'',
    ← mul_assoc, mul_assoc (boundary Γ y σ), e.eq]
  symm
  calc
    _ = (boundary Γ y σ * boundary Γ y' σ) * (σ • f τ) * (boundary Γ y'' σ)⁻¹ := by
      rw [hf τ, smul_mul', smul_mul', smul_inv']
      group
    _ = _ := by rw [hf σ, Subgroup.mem_center_iff.mp (hz σ τ), mul_assoc (σ • f τ)]

private theorem mul_boundary {x y : S} (h : ∀ τ : Γ, Commute x (boundary Γ y τ)) (σ : Γ) :
    boundary Γ (x * y) σ = boundary Γ x σ * boundary Γ y σ := by
  have e : Commute (σ • x) (boundary Γ y σ)⁻¹ := by
    have ha := congrArg (fun a : S => σ • a) (h σ⁻¹).eq
    simpa only [Commute, SemiconjBy, boundary, smul_mul', smul_inv', smul_inv_smul,
      mul_inv_rev, inv_inv] using ha
  calc
    _ = x * boundary Γ y σ * (σ • x)⁻¹ := by
      simp only [boundary, smul_mul']
      group
    _ = _ := by
      have he : Commute (σ • x)⁻¹ (boundary Γ y σ) := by simpa using e.inv_left.inv_right
      rw [mul_assoc, ← he.eq, ← mul_assoc]
      rfl

private theorem local_cancellation {i i' k k' : S}
    (hk : ∀ σ, boundary Γ k σ ∈ Subgroup.center S)
    (hk' : ∀ σ, boundary Γ k' σ ∈ Subgroup.center S)
    (hi : ∀ σ, Commute i (boundary Γ i' σ)) (σ : Γ) :
    boundary Γ (i * k) σ * boundary Γ (i' * k') σ =
      boundary Γ (i * i' * (k' * k)) σ := by
  have ek (x : S) := mul_boundary (x := x) (y := k)
    (fun τ => Subgroup.mem_center_iff.mp (hk τ) x) σ
  have ek' (x : S) := mul_boundary (x := x) (y := k')
    (fun τ => Subgroup.mem_center_iff.mp (hk' τ) x) σ
  rw [← mul_assoc (i * i'), ek, ek, ek', ek', mul_boundary hi,
    mul_assoc (boundary Γ i σ), ← Subgroup.mem_center_iff.mp (hk σ)]
  simp only [mul_assoc]

end Boundaries

variable {Γ S G : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group G]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] {D : CoeffComplex Γ}
  (P : DescentCover D S G)

private theorem project_boundary (z : D.C) (y : S) (σ : Γ) :
    P.π (boundary Γ y σ) = P.c (D.γ σ z / z) * boundary Γ (P.c z * P.π y) σ := by
  have he := Subgroup.mem_center_iff.mp
    (P.centralC (show P.c (D.γ σ z) ∈ P.c.range from ⟨_, rfl⟩)) (P.π (boundary Γ y σ))
  simp only [boundary, map_mul, map_inv, P.equivariant] at he ⊢
  rw [map_div, div_eq_mul_inv, smul_mul', ← P.actC]
  calc
    _ = P.c (D.γ σ z) * (P.π y * (σ • P.π y)⁻¹) * (P.c (D.γ σ z))⁻¹ := by
      rw [← he, mul_inv_cancel_right]
    _ = _ := by group

private theorem global_cycle {z z' z'' : D.C} {y y' y'' : S}
    (hu : ∀ σ, boundary Γ (P.c z * P.π y) σ * boundary Γ (P.c z' * P.π y') σ =
      boundary Γ (P.c z'' * P.π y'') σ)
    (hc : ∀ σ τ, Commute (boundary Γ y σ) (boundary Γ y' τ)) :
    ∃ t : D.cycles, t.val.1 = 1 ∧ t.val.2.2 = z * z' / z'' ∧
      ∀ σ, P.b (t.val.2.1 σ) =
        boundary Γ y σ * boundary Γ y' σ * (boundary Γ y'' σ)⁻¹ := by
  let v := z * z' / z''
  let d := fun σ => boundary Γ y σ * boundary Γ y' σ * (boundary Γ y'' σ)⁻¹
  have hd (σ : Γ) : P.π (d σ) = P.c (D.γ σ v / v) := by
    dsimp only [d, v]
    rw [map_mul, map_inv, map_mul, P.project_boundary z, P.project_boundary z',
      P.project_boundary z'', cancel_factors P.c P.centralC _ _ _ (hu σ)]
    apply congrArg P.c
    rw [map_div (D.γ σ), map_mul (D.γ σ), div_mul_div_comm, div_div_div_comm]
  have hr (σ : Γ) : d σ ∈ P.b.range := P.preimage _ ⟨_, (hd σ).symm⟩
  choose f hf using hr
  have hl : IsLocallyConstant f := by
    apply IsLocallyConstant.desc f P.b _ P.injB
    have hb (a : S) : IsLocallyConstant (boundary Γ a) :=
      (P.discrete a).comp (fun x => a * x⁻¹)
    rw [show P.b ∘ f = d from funext hf]
    exact ((hb y).mul (hb y')).mul (hb y'').inv
  have hz (σ τ : Γ) : σ • d τ ∈ Subgroup.center S := by
    rw [← hf, ← P.actB]
    exact P.centralB ⟨_, rfl⟩
  have ht : D.IsCycle (1, f, v) := by
    refine ⟨IsLocallyConstant.one, hl, ?_, ?_, ?_⟩
    · simp
    · intro σ τ
      change D.β σ (f τ) * f σ = D.f 1 * f (σ * τ)
      rw [map_one, one_mul]
      apply P.injB
      rw [map_mul, P.actB, hf, hf, hf]
      exact cocycle_defect (y'' := y'') d (fun _ => rfl) hc hz σ τ
    · intro σ
      change D.γ σ v = D.g (f σ) * v
      apply P.injC
      rw [map_mul, ← P.square, hf, hd, ← map_mul, div_mul_cancel]
  exact ⟨⟨_, ht⟩, rfl, rfl, hf⟩

private theorem solve_pair {z w : D.C} {y x : S} {t : D.cycles}
    (ht : P.IsPair z w y x t) (σ : Γ) :
    boundary Γ y σ = P.b (t.val.2.1 σ) * boundary Γ x σ := by
  rw [Subgroup.mem_center_iff.mp
    (P.centralB (show P.b (t.val.2.1 σ) ∈ P.b.range from ⟨_, rfl⟩)) (boundary Γ x σ)
      |>.symm, ht.2.2]
  unfold boundary
  group

private theorem local_product {Λ T H : Type u} [Group Λ] [TopologicalSpace Λ]
    [Group T] [Group H] [MulDistribMulAction Λ T] [MulDistribMulAction Λ H]
    {E : CoeffComplex Λ} {Q : DescentCover E T H}
    [Subsingleton D.A] (L : DescentLocalization P Q)
    {z z' z'' : D.C} {y y' y'' : S} {t : D.cycles}
    (hv : t.val.2.2 = z * z' / z'')
    (ht : ∀ σ, P.b (t.val.2.1 σ) =
      boundary Γ y σ * boundary Γ y' σ * (boundary Γ y'' σ)⁻¹)
    {w w' : E.C} {i i' k k' : T} {r r' r'' : E.cycles}
    (hk : ∀ σ, boundary Λ k σ ∈ Subgroup.center T)
    (hk' : ∀ σ, boundary Λ k' σ ∈ Subgroup.center T)
    (hi : ∀ σ, Commute i (boundary Λ i' σ))
    (hr : Q.IsPair (L.c z) w (L.sc y) (i * k) r)
    (hr' : Q.IsPair (L.c z') w' (L.sc y') (i' * k') r')
    (hr'' : Q.IsPair (L.c z'') (w * w') (L.sc y'') (i * i' * (k' * k)) r'') :
    r * r' / r'' = L.cycles t := by
  apply Subtype.ext
  apply Prod.ext
  · change r.val.1 * r'.val.1 / r''.val.1 = 1
    rw [hr.1, hr'.1, hr''.1, one_mul, div_one]
  apply Prod.ext
  · funext σ
    have e (a : S) : L.sc (boundary Γ a (L.ρ σ)) = boundary Λ (L.sc a) σ := by
      rw [boundary, map_mul, map_inv, L.actSC, boundary]
    change r.val.2.1 σ * r'.val.2.1 σ / r''.val.2.1 σ = L.b (t.val.2.1 (L.ρ σ))
    apply Q.injB
    rw [← L.squareB, ht, map_mul L.sc, map_inv L.sc, map_mul L.sc, e, e, e,
      Q.solve_pair hr, Q.solve_pair hr', Q.solve_pair hr'',
      cancel_factors Q.b Q.centralB _ _ _ (local_cancellation hk hk' hi σ)]
  · change r.val.2.2 * r'.val.2.2 / r''.val.2.2 = L.c t.val.2.2
    rw [hr.2.1, hr'.2.1, hr''.2.1, hv, map_div, map_mul, div_mul_div_comm,
      div_div_div_cancel_right]

end DescentCover

/-- The discrepancy of the local products is the localization
of one global central cycle at every place. -/
theorem descentCentralProduct : DescentCentralProductStatement.{u} := by
  intro Γ _ _ D _ S G _ _ _ _ P z z' z'' y y' y'' hu hc
  obtain ⟨t, ha, hv, ht⟩ := P.global_cycle hu hc
  refine ⟨t, ha, hv, ht, ?_⟩
  intro Λ _ _ E _ T H _ _ _ _ Q L w w' i i' k k' r r' r'' hk hk' hi hr hr' hr''
  have h := P.local_product L hv ht hk hk' hi hr hr' hr''
  refine ⟨h, ?_⟩
  rw [← map_mul, ← map_div, h]
  rfl

end Langlands.Stabilization.Descent
