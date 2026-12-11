import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-! # Twisting a Hilbert representation by a continuous real character

For a Hilbert representation `π` of `G` and a continuous character `c : G →* ℝˣ`, the operators
`c(g) π(g)` form a Hilbert representation `π.twist c hc` on the same space. Closed invariant
subspaces are the same for both, so irreducibility is unchanged (`isIrreducible_twist`). A
central character `ω` of `π` becomes `c ω` (`hasCentralCharacter_twist`). When `c` is trivial on
`⁰G`, the twist agrees with `π` on `⁰G` and on `K`, so temperedness is unchanged
(`isTempered_twist`).
-/

noncomputable section

open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

namespace HilbertRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G] (π : HilbertRepresentation G)
  (c : G →* ℝˣ) (hc : Continuous c)

/-- The operators `g ↦ c(g) π(g)`. -/
def twistAction : G →* (π.Space →L[ℂ] π.Space) where
  toFun g := ((c g : ℝ) : ℂ) • π.action g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Units.val_mul, Complex.ofReal_mul]
    rw [smul_mul_smul_comm]

/-- **The twist of `π` by a continuous real character `c`**: the operators `c(g) π(g)` on the
space of `π`. -/
abbrev twist : HilbertRepresentation G where
  Space := π.Space
  action := π.twistAction c
  continuous_action := by
    change Continuous fun p : G × π.Space => ((c p.1 : ℝ) : ℂ) • π.action p.1 p.2
    exact (Complex.continuous_ofReal.comp (Units.continuous_val.comp
      (hc.comp continuous_fst))).smul π.continuous_action

@[simp]
theorem twist_action_apply (g : G) (x : π.Space) :
    (π.twist c hc).action g x = ((c g : ℝ) : ℂ) • π.action g x :=
  rfl

theorem twist_action_eq_of_eq_one {g : G} (hg : c g = 1) :
    (π.twist c hc).action g = π.action g := by
  show ((c g : ℝ) : ℂ) • π.action g = π.action g
  rw [hg]
  simp

omit [TopologicalSpace G] in
theorem ofReal_character_ne_zero (g : G) : ((c g : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Units.ne_zero _)

/-- Twisting by a continuous real character preserves topological irreducibility. -/
theorem isIrreducible_twist : (π.twist c hc).IsIrreducible ↔ π.IsIrreducible := by
  have hinv : ∀ W : Submodule ℂ π.Space,
      (∀ g : G, ∀ w ∈ W, (π.twist c hc).action g w ∈ W) ↔ ∀ g : G, ∀ w ∈ W, π.action g w ∈ W := by
    intro W
    refine forall_congr' fun g => forall₂_congr fun w _ => ?_
    rw [twist_action_apply]
    exact Submodule.smul_mem_iff _ (ofReal_character_ne_zero c g)
  exact and_congr Iff.rfl
    (forall_congr' fun W => forall_congr' fun _ => imp_congr (hinv W) Iff.rfl)

/-- The character `z ↦ c(z)` of the centre, with complex values. -/
def centerCharacter : Subgroup.center G →* ℂˣ :=
  (Units.map (Complex.ofRealHom : ℝ →+* ℂ).toMonoidHom).comp (c.comp (Subgroup.center G).subtype)

omit [TopologicalSpace G] in
@[simp]
theorem coe_centerCharacter (z : Subgroup.center G) :
    ((centerCharacter c z : ℂˣ) : ℂ) = ((c (z : G) : ℝ) : ℂ) :=
  rfl

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

/-- A central character `ω` of `π` gives the central character `c ω` of the twist. -/
theorem hasCentralCharacter_twist {ω : Subgroup.center G →* ℂˣ}
    (h : HasCentralCharacter R (linearRepresentation π.action) ω) :
    HasCentralCharacter R (linearRepresentation (π.twist c hc).action) (centerCharacter c * ω) := by
  intro z v
  change ((c (z : G) : ℝ) : ℂ) • π.action (z : G) v = _
  have hz : π.action (z : G) v = ((ω z : ℂˣ) : ℂ) • v := h z v
  rw [hz, smul_smul, MonoidHom.mul_apply, Units.val_mul, coe_centerCharacter]

variable {c}

/-- If `c` is trivial on `⁰G`, the twist has the same `K`-finite vectors as `π`. -/
theorem mem_kFiniteVectors_twist (hc1 : ∀ g : R.zeroGroup, c g.val = 1) (v : π.Space) :
    v ∈ kFiniteVectors (linearRepresentation (π.twist c hc).action) R.maximalCompact ↔
      v ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact := by
  rw [mem_kFiniteVectors_iff, mem_kFiniteVectors_iff]
  have hfun : (fun k : R.maximalCompact =>
      linearRepresentation (π.twist c hc).action (k : G) v) =
        fun k : R.maximalCompact => linearRepresentation π.action (k : G) v := by
    funext k
    change ((c (k : G) : ℝ) : ℂ) • π.action (k : G) v = π.action (k : G) v
    rw [hc1 ⟨k, R.maximalCompact_le_zeroGroup k.2⟩]
    simp
  rw [hfun]

/-- If `c` is trivial on `⁰G`, twisting by `c` preserves temperedness. -/
theorem isTempered_twist [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} (hc1 : ∀ g : R.zeroGroup, c g.val = 1)
    (h : IsTempered R π μ) : IsTempered R (π.twist c hc) μ := by
  have hact : ∀ (g : R.zeroGroup) (x : π.Space),
      ((c (g : G) : ℝ) : ℂ) • π.action (g : G) x = π.action (g : G) x := by
    intro g x
    rw [hc1 g]
    simp
  refine ⟨fun g x y => ?_, fun p hp v hv w hw => ?_⟩
  · change ⟪((c (g : G) : ℝ) : ℂ) • π.action (g : G) x,
      ((c (g : G) : ℝ) : ℂ) • π.action (g : G) y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hact g x, hact g y]
    exact h.1 g x y
  · rw [π.mem_kFiniteVectors_twist hc R hc1] at hv hw
    have hfun : (fun g : R.zeroGroup => ⟪v, (π.twist c hc).action (g : G) w⟫_ℂ) =
        fun g : R.zeroGroup => ⟪v, π.action (g : G) w⟫_ℂ := by
      funext g
      change ⟪v, ((c (g : G) : ℝ) : ℂ) • π.action (g : G) w⟫_ℂ = _
      rw [hact g w]
    rw [hfun]
    exact h.2 p hp v hv w hw

/-! ### Representations isomorphic to a twist

Let `e : π → π₀` be an isometric isomorphism with `e (π(g) x) = c(g) π₀(g) (e x)`. -/

section Transport

variable {π₀ : HilbertRepresentation G} (e : π.Space ≃ₗᵢ[ℂ] π₀.Space)
  (he : ∀ (g : G) (x : π.Space), e (π.action g x) = ((c g : ℝ) : ℂ) • π₀.action g (e x))
include he

omit [IsTopologicalGroup G] in
/-- An intertwining isometry `ι : σ → π₀` gives the intertwining isometry `e⁻¹ ι` from the
twist of `σ` by `c` to `π`. -/
theorem twist_intertwining_of_equiv {σ : HilbertRepresentation G}
    (ι : σ.Space →ₗᵢ[ℂ] π₀.Space)
    (hι : ∀ (g : G) (x : σ.Space), ι (σ.action g x) = π₀.action g (ι x))
    (g : G) (x : σ.Space) :
    (e.symm.toLinearIsometry.comp ι) ((σ.twist c hc).action g x) =
      π.action g ((e.symm.toLinearIsometry.comp ι) x) := by
  change e.symm (ι (((c g : ℝ) : ℂ) • σ.action g x)) = π.action g (e.symm (ι x))
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply, map_smul, hι]

/-- A central character `ω` of `π₀` gives the central character `c ω` of `π`. -/
theorem hasCentralCharacter_of_equiv {ω : Subgroup.center G →* ℂˣ}
    (h : HasCentralCharacter R (linearRepresentation π₀.action) ω) :
    HasCentralCharacter R (linearRepresentation π.action) (centerCharacter c * ω) := by
  intro z v
  apply e.injective
  change e (π.action (z : G) v) = e ((((centerCharacter c * ω) z : ℂˣ) : ℂ) • v)
  have hz : π₀.action (z : G) (e v) = ((ω z : ℂˣ) : ℂ) • e v := h z (e v)
  rw [he, hz, map_smul, smul_smul, MonoidHom.mul_apply, Units.val_mul, coe_centerCharacter]

end Transport

omit [IsTopologicalGroup G] in
/-- Composing with an isometric isomorphism preserves pairwise orthogonality of ranges. -/
theorem orthogonal_comp_equiv {π₀ : HilbertRepresentation G} (e : π₀.Space ≃ₗᵢ[ℂ] π.Space)
    {n : ℕ} {σ : Fin n → HilbertRepresentation G} (ι : ∀ i, (σ i).Space →ₗᵢ[ℂ] π₀.Space)
    (h : ∀ i j, i ≠ j → ∀ (x : (σ i).Space) (y : (σ j).Space), ⟪ι i x, ι j y⟫_ℂ = 0)
    (i j : Fin n) (hij : i ≠ j) (x : (σ i).Space) (y : (σ j).Space) :
    ⟪(e.toLinearIsometry.comp (ι i)) x, (e.toLinearIsometry.comp (ι j)) y⟫_ℂ = 0 := by
  change ⟪e (ι i x), e (ι j y)⟫_ℂ = 0
  rw [e.inner_map_map]
  exact h i j hij x y

omit [IsTopologicalGroup G] in
/-- Composing with an isometric isomorphism preserves spanning families of ranges. -/
theorem iSup_range_comp_equiv {π₀ : HilbertRepresentation G} (e : π₀.Space ≃ₗᵢ[ℂ] π.Space)
    {n : ℕ} {σ : Fin n → HilbertRepresentation G} (ι : ∀ i, (σ i).Space →ₗᵢ[ℂ] π₀.Space)
    (h : (⨆ i, LinearMap.range (ι i).toLinearMap) = ⊤) :
    (⨆ i, LinearMap.range (e.toLinearIsometry.comp (ι i)).toLinearMap) = ⊤ := by
  have hr (i : Fin n) : LinearMap.range (e.toLinearIsometry.comp (ι i)).toLinearMap =
      (LinearMap.range (ι i).toLinearMap).map e.toLinearEquiv.toLinearMap :=
    LinearMap.range_comp _ _
  rw [iSup_congr hr, ← Submodule.map_iSup, h, Submodule.map_top, LinearEquiv.range]

end HilbertRepresentation

end Langlands.RealReductive
