import Langlands.Representation.Jacquet.CharacterAveraging

/-! # Simultaneous restriction of a comparison to test sections -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Jacquet.Localization Whittaker

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
  {U : Subgroup G} {χ : U →* ℂˣ} {A : Submodule ℂ V} {B : Submodule ℂ W}

/-- A stable space on which restriction detects every character functional. -/
def TestsCharacter (ρ : Representation ℂ G V) (U : Subgroup G) (χ : U →* ℂˣ)
    (A : Submodule ℂ V) : Prop :=
  (∀ (u : U) v, v ∈ A → ρ u v ∈ A) ∧
    ∀ L : functionals U χ ρ, (∀ v ∈ A, L.val v = 0) → L.val = 0

/-- On a Whittaker line a single nonvanishing evaluation suffices. -/
theorem testsCharacter_of_unique (hA : ∀ (u : U) v, v ∈ A → ρ u v ∈ A)
    (L : functionals U χ ρ) (hL : ∀ J : functionals U χ ρ, ∃ c : ℂ, J = c • L)
    {v : V} (hv : v ∈ A) (hne : L.val v ≠ 0) : TestsCharacter ρ U χ A := by
  refine ⟨hA, ?_⟩
  intro J hJ
  obtain ⟨c, rfl⟩ := hL J
  have hc : c * L.val v = 0 := hJ v hv
  rw [(mul_eq_zero.mp hc).resolve_right hne, zero_smul]
  rfl

theorem TestsCharacter.prod (hA : TestsCharacter ρ U χ A) (hB : TestsCharacter σ U χ B) :
    TestsCharacter (ρ.prod σ) U χ (A.prod B) := by
  refine ⟨fun u v hv => ⟨hA.1 u _ hv.1, hB.1 u _ hv.2⟩, ?_⟩
  intro L hL
  let l : functionals U χ ρ := ⟨L.val.comp (LinearMap.inl ℂ V W), fun u v => by
    change L.val (ρ u v, 0) = (χ u : ℂ) * L.val (v, 0)
    rw [← L.property u]
    change _ = L.val (ρ u v, σ u 0)
    rw [map_zero]⟩
  let r : functionals U χ σ := ⟨L.val.comp (LinearMap.inr ℂ V W), fun u w => by
    change L.val (0, σ u w) = (χ u : ℂ) * L.val (0, w)
    rw [← L.property u]
    change _ = L.val (ρ u 0, σ u w)
    rw [map_zero]⟩
  have hl := hA.2 l (fun v hv => hL (v, 0) ⟨hv, B.zero_mem⟩)
  have hr := hB.2 r (fun w hw => hL (0, w) ⟨A.zero_mem, hw⟩)
  refine LinearMap.ext fun ⟨v, w⟩ => ?_
  calc
    L.val (v, w) = L.val ((v, 0) + (0, w)) := by simp
    _ = l.val v + r.val w := map_add L.val _ _
    _ = 0 := by rw [hl, hr]; simp

theorem TestsCharacter.span (hA : TestsCharacter ρ U χ A) : relations ρ U χ ⊔ A = ⊤ := by
  by_contra hn
  obtain ⟨L, hL, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let J : functionals U χ ρ := ⟨L, fun u v => by
    have h := LinearMap.mem_ker.mp (hk (Submodule.mem_sup_left (sub_mem_relations ρ U χ u v)))
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h⟩
  exact hL (hA.2 J (fun _ hv => hk (Submodule.mem_sup_right hv)))

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
private theorem smooth_pair (hρ : IsSmooth ρ) (hσ : IsSmooth σ) : IsSmooth (ρ.prod σ) := by
  rintro ⟨v, w⟩
  obtain ⟨K, hK⟩ := hρ v
  obtain ⟨H, hH⟩ := hσ w
  refine ⟨K ⊓ H, fun g => Prod.ext ?_ ?_⟩
  · exact hK ⟨g, g.property.1⟩
  · exact hH ⟨g, g.property.2⟩

/-- A linear relation stable under simultaneous translation can be tested
on the two test spaces. The same character average preserves the relation
and both functional values. -/
theorem TestsCharacter.compare (hA : TestsCharacter ρ U χ A) (hB : TestsCharacter σ U χ B)
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) (hχ : IsOpen (χ.ker : Set U))
    (S : ℕ → OpenSubgroup U) (hS : ∀ k, IsCompact (S k : Set U))
    (hm : Monotone S) (hu : ∀ u : U, ∃ k, u ∈ S k)
    (L : functionals U χ ρ) (M : functionals U χ σ)
    (R : V → W → Prop)
    (hadd : ∀ ⦃v w v' w'⦄, R v w → R v' w' → R (v + v') (w + w'))
    (hsmul : ∀ (c : ℂ) ⦃v w⦄, R v w → R (c • v) (c • w))
    (htr : ∀ (u : U) ⦃v w⦄, R v w → R (ρ u v) (σ u w))
    (htest : ∀ ⦃v w⦄, v ∈ A → w ∈ B → R v w → M.val w = L.val v)
    {v : V} {w : W} (h : R v w) : M.val w = L.val v := by
  let C : Submodule ℂ (V × W) := {
    carrier := {x | R x.1 x.2}
    zero_mem' := by simpa using hsmul 0 h
    add_mem' := fun hx hy => hadd hx hy
    smul_mem' := fun c _ hx => hsmul c hx }
  have hp := smooth_pair hρ hσ
  have hab := hA.prod hB
  obtain ⟨k, hk⟩ := eventually_characterAverage_mem hp hχ S hS hm hu (A.prod B) hab.1 hab.span (v, w)
  let x := characterAverage hp hχ (S k) (hS k) (v, w)
  have hx : x ∈ C := characterAverage_mem hp hχ (S k) (hS k) C (fun u _ ht => htr u ht) h
  have he := htest (v := x.1) (w := x.2) (hk k le_rfl).1 (hk k le_rfl).2 hx
  have hl : L.val x.1 = L.val v := apply_characterAverage hp hχ (S k) (hS k)
    (L.val.comp (LinearMap.fst ℂ V W)) (v, w) (fun u _ => L.property u v)
  have hr : M.val x.2 = M.val w := apply_characterAverage hp hχ (S k) (hS k)
    (M.val.comp (LinearMap.snd ℂ V W)) (v, w) (fun u _ => M.property u w)
  exact hr.symm.trans (he.trans hl)

end Langlands.Endoscopy.GenericIntertwining
