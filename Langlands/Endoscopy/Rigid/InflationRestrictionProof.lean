import Langlands.Endoscopy.Rigid.CohomologyStatement

/-! # Exactness of the inflation–restriction sequence (3.5) for `H¹(u → W, Z → G)`

Kaletha 2016, (3.5): inflation `H¹(Γ, G) → H¹(u → W, Z → G)` is injective, and its image is
the set of classes whose restriction to `u` is trivial. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit

universe u v

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K] (W : UExtension F K)
  {G : Type v} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G] {Z : Subgroup G}

/-- Two Galois cocycles are cohomologous exactly when their inflations to `W` are: the
surjection `W → Γ` identifies the two conditions pointwise. -/
theorem inflateCocycle_rel_iff (c₁ c₂ : Cocycle (K ≃ₐ[F] K) G) :
    cohomologySetoid W.carrier G (inflateCocycle W c₁) (inflateCocycle W c₂) ↔
      cohomologySetoid (K ≃ₐ[F] K) G c₁ c₂ := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun σ => ?_⟩
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    exact ha w
  · rintro ⟨a, ha⟩
    exact ⟨a, fun w => ha (W.proj w)⟩

/-- Inflation `H¹(Γ, G) → H¹(u → W, Z → G)` is injective. -/
theorem inflation_injective :
    Function.Injective
      (inflation (Z := Z) W : LocallyConstantH1 (K ≃ₐ[F] K) G → RigidH1 W G Z) := by
  intro x y h
  apply Subtype.ext
  rw [← (Classical.choose_spec x.property).2, ← (Classical.choose_spec y.property).2]
  apply Quotient.sound
  exact (inflateCocycle_rel_iff W _ _).mp (Quotient.exact (s := rigidSetoid W G Z) h)

/-- A cocycle on `W` that is trivial on `u` is constant on the fibres of `W → Γ`. -/
theorem cocycle_eq_of_proj_eq (z : Cocycle W.carrier G) (hz : ∀ x, z.val (W.incl x) = 1)
    {w₁ w₂ : W.carrier} (hw : W.proj w₁ = W.proj w₂) : z.val w₁ = z.val w₂ := by
  have hk : w₁⁻¹ * w₂ ∈ W.proj.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hw, inv_mul_cancel]
  rw [← W.range_incl] at hk
  obtain ⟨x, hx⟩ := hk
  have h₂ : w₂ = w₁ * W.incl x := by rw [hx, mul_inv_cancel_left]
  rw [h₂, z.property, hz, smul_one, mul_one]

/-- A rigid cocycle trivial on `u` is the inflation of a locally constant Galois cocycle. -/
theorem exists_inflateCocycle_eq (z : RigidCocycle W G Z) (hz : ∀ x, z.val.val (W.incl x) = 1) :
    ∃ c : Cocycle (K ≃ₐ[F] K) G, IsLocallyConstant c.val ∧ inflateCocycle W c = z.val := by
  choose s hs using W.surjective_proj
  let c : Cocycle (K ≃ₐ[F] K) G := ⟨fun σ => z.val.val (s σ), fun σ τ => by
    change z.val.val (s (σ * τ)) = z.val.val (s σ) * σ • z.val.val (s τ)
    rw [cocycle_eq_of_proj_eq W z.val hz (w₁ := s (σ * τ)) (w₂ := s σ * s τ)
      (by rw [map_mul, hs, hs, hs]), z.val.property, W.smul_def, hs]⟩
  have hc : ∀ w, c.val (W.proj w) = z.val.val w := fun w =>
    cocycle_eq_of_proj_eq W z.val hz (hs _)
  refine ⟨c, ?_, Subtype.ext (funext hc)⟩
  have := krullTopology_t2 (K := F) (L := K)
  have hq := Topology.IsQuotientMap.of_surjective_continuous W.surjective_proj W.continuous_proj
  intro S
  rw [← hq.isCoinducing.isOpen_preimage]
  have hpre : W.proj ⁻¹' (c.val ⁻¹' S) = z.val.val ⁻¹' S := by
    ext w
    simp only [Set.mem_preimage, hc]
  rw [hpre]
  exact z.property.1 S

variable (hZ : Z ≤ Subgroup.center G) (hZσ : ∀ (σ : K ≃ₐ[F] K) (g : G), g ∈ Z → σ • g ∈ Z)

/-- Exactness at `H¹(u → W, Z → G)`: a class has trivial restriction to `u` exactly when it is
inflated from `H¹(Γ, G)`. -/
theorem restriction_eq_one_iff (x : RigidH1 W G Z) :
    (restriction W hZ hZσ x).val = 1 ↔ x ∈ Set.range (inflation W) := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  constructor
  · intro h
    have hz : ∀ x, z.val.val (W.incl x) = 1 := fun x => DFunLike.congr_fun h x
    obtain ⟨c, hlc, hcz⟩ := exists_inflateCocycle_eq W z hz
    let y : LocallyConstantH1 (K ≃ₐ[F] K) G := ⟨Quotient.mk _ c, c, hlc, rfl⟩
    refine ⟨y, Quotient.sound ?_⟩
    obtain ⟨a, ha⟩ := (inflateCocycle_rel_iff W _ _).mpr
      (Quotient.exact (Classical.choose_spec y.property).2)
    refine ⟨a, fun w => ?_⟩
    rw [← hcz]
    exact ha w
  · rintro ⟨y, hy⟩
    rw [← hy]
    refine MonoidHom.ext fun x => ?_
    change (Classical.choose y.property).val (W.proj (W.incl x)) = 1
    rw [W.proj_incl]
    exact cocycle_one _

/-- Kaletha 2016, (3.5) at its first two terms. -/
theorem inflationRestriction : InflationRestrictionStatement.{u, v} := by
  intro F K _ _ _ _ W G _ _ Z hZ hZσ
  exact ⟨inflation_injective W, restriction_eq_one_iff W hZ hZσ⟩

end Langlands.Endoscopy.Rigid
