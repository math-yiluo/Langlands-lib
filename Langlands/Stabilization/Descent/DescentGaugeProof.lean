import Langlands.Stabilization.Descent.DescentGauge

/-! # The lifted class equation and central correction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open TwistedElliptic DescentGauge

universe u

variable {Γ : Type u} [Group Γ] {D : CoeffComplex Γ} (R : Presentation D)

private theorem lift_middle (V β : Γ → R.S) (a : R.S) (σ : Γ) :
    R.adjust V a σ / β σ ∈ R.proj.ker ↔
      D.β σ (R.proj a) / R.proj a = R.proj (V σ) / R.proj (β σ) := by
  rw [MonoidHom.mem_ker, Presentation.adjust, map_div, map_mul, map_div, R.equiv,
    ← mul_div_right_comm, ← div_div_eq_mul_div, div_right_comm, div_eq_one, eq_comm]

private theorem lift_equation [TopologicalSpace Γ] [Subsingleton D.A]
    (hr : R.Laws) (x y : D.cycles) (V β : Γ → R.S) (t : R.U)
    (hx : ∀ σ, x.val.2.1 σ = R.proj (V σ)) (ht : x.val.2.2 = R.out t)
    (hy : ∀ σ, y.val.2.1 σ = R.proj (β σ)) (hu : y.val.2.2 = 1) :
    D.classOf x = D.classOf y ↔ ∃ a : R.S,
      (∀ σ, R.adjust V a σ / β σ ∈ R.proj.ker) ∧ t / R.n (R.π a) ∈ R.out.ker := by
  rw [← div_eq_one, ← map_div]
  change (QuotientGroup.mk (x / y) : D.cycles ⧸ D.boundaries) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  change (∃ w, D.boundary w = (x / y).val) ↔ _
  constructor
  · rintro ⟨⟨u, b⟩, h⟩
    obtain ⟨a, rfl⟩ := hr.1 b
    refine ⟨a, fun σ => (lift_middle R V β a σ).mpr ?_, ?_⟩
    · have he := congrArg (fun z : D.Triples => z.2.1 σ) h
      change D.f (u σ) * D.β σ (R.proj a) / R.proj a = x.val.2.1 σ / y.val.2.1 σ at he
      rwa [Subsingleton.elim (u σ) 1, map_one, one_mul, hx, hy] at he
    · have he := congrArg (fun z : D.Triples => z.2.2) h
      change D.g (R.proj a) = x.val.2.2 / y.val.2.2 at he
      rw [ht, hu, div_one] at he
      rw [MonoidHom.mem_ker, map_div, R.square, he, div_self']
  · rintro ⟨a, ha, ht'⟩
    refine ⟨(1, R.proj a), Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun σ => ?_) ?_)⟩
    · change D.f 1 * D.β σ (R.proj a) / R.proj a = x.val.2.1 σ / y.val.2.1 σ
      rw [map_one, one_mul, hx, hy]
      exact (lift_middle R V β a σ).mp (ha σ)
    · change D.g (R.proj a) = x.val.2.2 / y.val.2.2
      rw [MonoidHom.mem_ker, map_div, R.square, div_eq_one] at ht'
      rw [ht, hu, div_one, ht']

private theorem central_lift [TopologicalSpace Γ] (hr : R.Laws) (t : R.U) (a : R.S)
    (h : t / R.n (R.π a) ∈ R.out.ker) :
    ∃ (b : R.S) (z : R.T), R.proj b = R.proj a ∧ z ∈ R.Z ∧ t / R.n (R.π b) = (R.n z)⁻¹ := by
  obtain ⟨_, _, hn, _, hf⟩ := hr
  -- Lifting the inverse residual gives the correction by division in the cover.
  obtain ⟨y, hy, he⟩ := (hn _).mp (R.out.ker.inv_mem h)
  obtain ⟨b, hb, z, hz, rfl⟩ := hf _ hy
  rw [MonoidHom.mem_ker] at hb
  refine ⟨a / b, z, by rw [map_div, hb, div_one], hz, ?_⟩
  rw [map_mul, inv_div] at he
  rw [map_div, map_div, div_div_eq_mul_div, mul_comm, mul_div_assoc, ← inv_div, ← he,
    mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem diff_div {S : Type u} [CommGroup S] [MulDistribMulAction Γ S]
    (a b : Γ → S) (σ τ : Γ) :
    differential (fun u => a u / b u) σ τ = differential a σ τ / differential b σ τ := by
  simp only [differential, smul_div', div_mul_div_comm]
  exact div_div_div_comm _ _ _ _

private theorem diff_adjust (V : Γ → R.S) (a : R.S) (σ τ : Γ) :
    differential (R.adjust V a) σ τ = differential V σ τ := by
  have he : R.adjust V a = fun s : Γ => V s / (s • a / a) := by
    funext s
    rw [Presentation.adjust, div_div_eq_mul_div, mul_div_right_comm]
  have hb : differential (fun s : Γ => s • a / a) σ τ = 1 := by
    rw [differential, smul_div', ← mul_smul, mul_comm, div_mul_div_cancel, div_self']
  rw [he, diff_div, hb, div_one]

/-- MW VII.6.9 (9)–(10) and the torus differential of the rational cochain. -/
theorem descentGauge : DescentGaugeStatement.{u} := by
  intro Γ _ _ D _ R hr x y V β t hx ht hy hu
  have he := lift_equation R hr x y V β t hx ht hy hu
  refine ⟨he, fun h => ?_⟩
  obtain ⟨a, ha, ht'⟩ := he.mp h
  obtain ⟨b, z, hb, hz, hres⟩ := central_lift R hr t a ht'
  let U : LocallyConstant Γ R.S := ⟨fun σ => σ • b, hr.2.1 b⟩
  let A := β / (V / U * LocallyConstant.const Γ b)
  have hA (σ : Γ) : A σ = β σ / R.adjust V b σ := rfl
  refine ⟨b, z, A, hz, hres, by rw [hres, map_inv, R.twist, inv_div], fun σ => ⟨hA σ, ?_⟩, ?_⟩
  · rw [hA, ← inv_div]
    apply R.proj.ker.inv_mem
    rw [lift_middle, hb]
    exact (lift_middle R V β a σ).mp (ha σ)
  · intro σ τ
    constructor
    · have hcy := y.property.2.2.2.1 σ τ
      rw [Subsingleton.elim (y.val.1 (σ, τ)) 1, map_one, one_mul, hy, hy, hy] at hcy
      rw [MonoidHom.mem_ker, differential, map_div, map_mul, R.equiv, mul_comm, hcy, div_self']
    · change differential (fun s => β s / R.adjust V b s) σ τ = _
      rw [diff_div, diff_adjust]

end Langlands.Stabilization.Descent
