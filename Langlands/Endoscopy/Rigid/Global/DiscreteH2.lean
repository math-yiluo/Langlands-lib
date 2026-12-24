import Langlands.Endoscopy.Rigid.Global.Gerbe

/-! # Degree two with discrete coefficients

The multiplicative normalized cochain model for the last term in (3.18)
of Kaletha, *Global rigid inner forms*, and for its local counterparts.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

universe u v w t

variable (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
  (A : Type v) [CommGroup A] [MulDistribMulAction Γ A]

/-- Normalized locally constant two-cocycles in multiplicative notation. -/
def discreteCocycles : Subgroup (Γ × Γ → A) where
  carrier := {c | IsLocallyConstant c ∧ c (1, 1) = 1 ∧ groupCohomology.IsMulCocycle₂ c}
  one_mem' := ⟨IsLocallyConstant.one, rfl, fun σ τ υ => by simp⟩
  mul_mem' := by
    rintro c d ⟨hc, hc1, hc2⟩ ⟨hd, hd1, hd2⟩
    refine ⟨hc.mul hd, by rw [Pi.mul_apply, hc1, hd1, one_mul], fun σ τ υ => ?_⟩
    simp only [Pi.mul_apply, smul_mul']
    rw [mul_mul_mul_comm, hc2, hd2, mul_mul_mul_comm]
  inv_mem' := by
    rintro c ⟨hc, hc1, hc2⟩
    refine ⟨hc.inv, by rw [Pi.inv_apply, hc1, inv_one], fun σ τ υ => ?_⟩
    simp only [Pi.inv_apply, smul_inv', ← mul_inv, hc2 σ τ υ]

/-- Coboundaries among the locally constant normalized cocycles. -/
def discreteBoundaries : Subgroup (discreteCocycles Γ A) where
  carrier := {c | ∃ b : Γ → A, IsLocallyConstant b ∧
    ∀ σ τ, c.val (σ, τ) * b (σ * τ) = b σ * σ • b τ}
  one_mem' := ⟨fun _ => 1, IsLocallyConstant.const 1, fun σ τ => by simp⟩
  mul_mem' := by
    rintro c d ⟨b, hb, h⟩ ⟨a, ha, k⟩
    refine ⟨fun σ => b σ * a σ, hb.mul ha, fun σ τ => ?_⟩
    change c.val (σ, τ) * d.val (σ, τ) * (b (σ * τ) * a (σ * τ)) = _
    rw [mul_mul_mul_comm, h, k, smul_mul', mul_mul_mul_comm]
  inv_mem' := by
    rintro c ⟨b, hb, h⟩
    refine ⟨fun σ => (b σ)⁻¹, hb.inv, fun σ τ => ?_⟩
    change (c.val (σ, τ))⁻¹ * (b (σ * τ))⁻¹ = _
    rw [smul_inv', ← mul_inv, h, mul_inv]

/-- Continuous degree two for a discrete module, as a group. -/
abbrev DiscreteH2 := (discreteCocycles Γ A) ⧸ (discreteBoundaries Γ A)

namespace DiscreteH2

variable {Γ A}

/-- Class of a normalized locally constant factor set. -/
def mk : discreteCocycles Γ A →* DiscreteH2 Γ A := QuotientGroup.mk' _

theorem mk_surjective : Function.Surjective (mk (Γ := Γ) (A := A)) :=
  QuotientGroup.mk'_surjective _

theorem mk_eq_one_iff (c : discreteCocycles Γ A) : mk c = 1 ↔
    ∃ b : Γ → A, IsLocallyConstant b ∧ ∀ σ τ, c.val (σ, τ) * b (σ * τ) = b σ * σ • b τ :=
  QuotientGroup.eq_one_iff c

theorem mk_eq_iff (c d : discreteCocycles Γ A) : mk c = mk d ↔
    ∃ b : Γ → A, IsLocallyConstant b ∧
      ∀ σ τ, c.val (σ, τ) * b (σ * τ) = b σ * (σ • b τ) * d.val (σ, τ) := by
  rw [← div_eq_one, ← map_div, mk_eq_one_iff]
  refine exists_congr fun b => and_congr_right fun _ => forall_congr' fun σ =>
    forall_congr' fun τ => ?_
  change c.val (σ, τ) / d.val (σ, τ) * b (σ * τ) = _ ↔ _
  rw [div_mul_eq_mul_div, div_eq_iff_eq_mul]

variable {Δ : Type w} [Group Δ] [TopologicalSpace Δ]
  {B : Type t} [CommGroup B] [MulDistribMulAction Δ B]
  (α : Δ →ₜ* Γ) (f : A →* B) (hf : ∀ (σ : Δ) a, f (α σ • a) = σ • f a)

/-- Restriction and change of coefficients at the cocycle level. -/
def mapCocycles : discreteCocycles Γ A →* discreteCocycles Δ B where
  toFun c := ⟨fun g => f (c.val (α g.1, α g.2)),
    (c.property.1.comp_continuous
      ((α.continuous.comp continuous_fst).prodMk (α.continuous.comp continuous_snd))).comp f,
    by simp only [map_one, c.property.2.1], fun σ τ υ => by
      have h := congrArg f (c.property.2.2 (α σ) (α τ) (α υ))
      rw [map_mul, map_mul, hf, ← map_mul α, ← map_mul α] at h
      exact h⟩
  map_one' := Subtype.ext (funext fun _ => map_one f)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul f _ _)

/-- Pullback along a continuous homomorphism with an equivariant coefficient map. -/
def map : DiscreteH2 Γ A →* DiscreteH2 Δ B :=
  QuotientGroup.map _ _ (mapCocycles α f hf) (by
    rintro c ⟨b, hb, h⟩
    refine ⟨fun σ => f (b (α σ)), (hb.comp_continuous α.continuous).comp f, fun σ τ => ?_⟩
    have e := congrArg f (h (α σ) (α τ))
    rw [map_mul, map_mul, hf, ← map_mul α] at e
    exact e)

theorem map_mk (c : discreteCocycles Γ A) : map α f hf (mk c) = mk (mapCocycles α f hf c) :=
  rfl

theorem map_id (x : DiscreteH2 Γ A) :
    map (ContinuousMonoidHom.id Γ) (MonoidHom.id A) (fun _ _ => rfl) x = x := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  rfl

theorem map_comp {Λ : Type*} [Group Λ] [TopologicalSpace Λ]
    {C : Type*} [CommGroup C] [MulDistribMulAction Λ C]
    (β : Λ →ₜ* Δ) (g : B →* C) (hg : ∀ (σ : Λ) b, g (β σ • b) = σ • g b)
    (x : DiscreteH2 Γ A) :
    map β g hg (map α f hf x) = map (α.comp β) (g.comp f)
      (fun σ a => (congrArg g (hf (β σ) a)).trans (hg σ (f a))) x := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  rfl

end DiscreteH2

end Langlands.Endoscopy.Rigid.Global
