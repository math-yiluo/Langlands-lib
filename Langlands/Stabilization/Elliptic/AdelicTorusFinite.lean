import Langlands.Stabilization.Elliptic.AdelicTorusUnramified

/-! # Localization of cocycles at finite Galois level -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic.AdelicLocalization

open GroupScheme GroupScheme.TorusPointsTensorGalois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Extend a local cocycle to a function on the ambient finite group using
representatives of right cosets of the image. -/
private theorem on_cosets {H G M : Type} [Group H] [Group G] [CommGroup M]
    [MulDistribMulAction H M] (r : H →* G) (z : H → M)
    (hz : ∀ σ τ, z (σ * τ) = z σ * σ • z τ)
    (hf : ∀ σ τ, r σ = r τ → z σ = z τ) :
    ∃ f : G → M, f 1 = 1 ∧ (∀ σ g, f (r σ * g) = z σ * σ • f g) ∧
      ((∀ σ, z σ = 1) → ∀ g, f g = 1) := by
  classical
  let q := Quotient.mk (QuotientGroup.rightRel r.range)
  let a (g : G) := if q g = q 1 then 1 else (q g).out
  have ha (g : G) : q (a g) = q g := by
    dsimp only [a]
    split
    · exact Eq.symm ‹_›
    · exact (q g).out_eq
  have hmem (g : G) : g * (a g)⁻¹ ∈ r.range :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (ha g))
  choose s hs using hmem
  refine ⟨fun g => z (s g), ?_, ?_, fun h g => h (s g)⟩
  · have h := hz 1 1
    rw [one_mul, one_smul] at h
    exact (hf _ 1 (by simp [hs, a])).trans (mul_eq_left.mp h.symm)
  · intro σ g
    have hq : q g = q (r σ * g) := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      exact ⟨σ, by simp⟩
    have he : a (r σ * g) = a g := by simp only [a, hq.symm]
    rw [← hz]
    exact hf _ _ (by rw [map_mul, hs, hs, he, mul_assoc])

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hs : IsSplitTorus (baseChanged F E T).toGrp)

def FinCoc (b : Gal(E/F) → AP F E T) : Prop :=
  ∀ g h, b (g * h) = b g * conj F E T g (b h)

/-- The finite-level local cochain. -/
def loc (b : Gal(E/F) → AP F E T) (p : Pl F) (τ : Γ F p) : LP F T p :=
  proj F E T p 1 (b (d F E p τ))

section

variable (b : Gal(E/F) → AP F E T) (hb : FinCoc F E T b)

include hb

omit [NumberField E] in
theorem loc_mul (p : Pl F) (τ : Γ F p) (g : Gal(E/F)) :
    proj F E T p 1 (b (d F E p τ * g)) = loc F E T b p τ * τ • proj F E T p 1 (b g) := by
  rw [hb, map_mul, proj_conj, one_mul, act_proj, mul_one]
  rfl

omit [NumberField E] in
theorem loc_cocycle (p : Pl F) (σ τ : Γ F p) :
    loc F E T b p (σ * τ) = loc F E T b p σ * σ • loc F E T b p τ := by
  unfold loc
  rw [map_mul, loc_mul F E T b hb]
  rfl

/-- Integral local trivializations exist almost everywhere. -/
theorem loc_eventually_trivial : ∀ᶠ v in cofinite, ∃ x ∈ integral F E T hs v,
    ∀ τ, loc F E T b (.inl v) τ = x * (τ • x)⁻¹ := by
  have hi : ∀ᶠ v in cofinite, ∀ g, proj F E T (.inl v) 1 (b g) ∈ integral F E T hs v :=
    eventually_all.mpr fun g => eventually_proj F E T hs (b g) 1
  filter_upwards [hi, eventually_unramified F E] with v hv he
  exact unramified_trivial F E T hs v he _ (loc_cocycle F E T b hb _)
    (fun σ => hv _) fun σ τ h => by rw [loc, loc, h]

include hs in
theorem fin_injective (ht : ∀ p, ∃ x : LP F T p, ∀ τ, loc F E T b p τ = x * (τ • x)⁻¹) :
    ∃ t : AP F E T, ∀ g, b g = t * (conj F E T g t)⁻¹ := by
  classical
  have hfin (v : FinPl F) : ∃ x : LP F T (.inl v),
      (∀ τ, loc F E T b (.inl v) τ = x * (τ • x)⁻¹) ∧
      ((∃ y ∈ integral F E T hs v, ∀ τ, loc F E T b (.inl v) τ = y * (τ • y)⁻¹) →
        x ∈ integral F E T hs v) := by
    by_cases h : ∃ y ∈ integral F E T hs v, ∀ τ, loc F E T b (.inl v) τ = y * (τ • y)⁻¹
    · obtain ⟨y, hy, h⟩ := h
      exact ⟨y, h, fun _ => hy⟩
    · obtain ⟨x, hx⟩ := ht (.inl v)
      exact ⟨x, hx, fun h' => (h h').elim⟩
  choose a ha hi using hfin
  choose c hc using ht
  let t : ∀ p, LP F T p := fun p => match p with
    | .inl v => a v
    | .inr w => c (.inr w)
  have ht' (p : Pl F) (τ : Γ F p) : loc F E T b p τ = t p * (τ • t p)⁻¹ := by
    cases p with
    | inl v => exact ha v τ
    | inr w => exact hc _ τ
  let f (p : Pl F) (g : Gal(E/F)) := (proj F E T p 1 (b g))⁻¹ * t p
  have he (p : Pl F) (τ : Γ F p) (g) : τ • f p g = f p (d F E p τ * g) := by
    dsimp only [f]
    rw [loc_mul F E T b hb, ht', smul_mul', smul_inv']
    group
  have hf : ∀ᶠ v in cofinite, ∀ g, f (.inl v) g ∈ integral F E T hs v := by
    apply eventually_all.mpr
    intro g
    filter_upwards [loc_eventually_trivial F E T hs b hb,
      eventually_proj F E T hs (b g) 1] with v h k
    exact (integral F E T hs v).mul_mem ((integral F E T hs v).inv_mem k) (hi v h)
  obtain ⟨x, hx⟩ := proj_glue F E T hs f he hf
  refine ⟨x, fun g => ?_⟩
  apply proj_ext F E T hs
  intro p h
  rw [map_mul, map_inv, proj_conj, hx, hx]
  dsimp only [f]
  rw [hb, map_mul, proj_conj, one_mul]
  group

end

include hs in
/-- Realize local cocycles already normalized to factor through the chosen level. -/
theorem fin_surjective (z : ∀ p, Γ F p → LP F T p)
    (hz : ∀ p σ τ, z p (σ * τ) = z p σ * σ • z p τ)
    (hf : ∀ p σ τ, d F E p σ = d F E p τ → z p σ = z p τ)
    (hi : ∀ᶠ v in cofinite, ∀ σ, z (.inl v) σ = 1) :
    ∃ b, FinCoc F E T b ∧ ∀ p σ, loc F E T b p σ = z p σ := by
  classical
  choose f h1 hmul htriv using fun p => on_cosets (d F E p) (z p) (hz p) (hf p)
  let q (h : Gal(E/F)) (p : Pl F) (g : Gal(E/F)) := (f p g)⁻¹ * f p (g * h)
  have he (h) (p : Pl F) (τ : Γ F p) (g) : τ • q h p g = q h p (d F E p τ * g) := by
    dsimp only [q]
    rw [mul_assoc, hmul, hmul, smul_mul', smul_inv']
    group
  have hi' (h) : ∀ᶠ v in cofinite, ∀ g, q h (.inl v) g ∈ integral F E T hs v := by
    filter_upwards [hi] with v hv
    intro g
    simpa only [q, htriv (.inl v) hv, inv_one, one_mul] using (integral F E T hs v).one_mem
  choose b hb using fun h => proj_glue F E T hs (q h) (he h) (hi' h)
  refine ⟨b, ?_, ?_⟩
  · intro g h
    apply proj_ext F E T hs
    intro p a
    rw [map_mul, proj_conj, hb, hb, hb]
    dsimp only [q]
    rw [mul_assoc a]
    group
  · intro p σ
    rw [loc, hb]
    dsimp only [q]
    rw [← mul_one (d F E p σ), one_mul, hmul, h1, smul_one, inv_one, one_mul, mul_one]

end Langlands.Stabilization.Elliptic.AdelicLocalization
