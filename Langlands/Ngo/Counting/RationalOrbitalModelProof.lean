import Langlands.Ngo.Counting.RationalOrbitalModel
import Langlands.Ngo.Counting.UnitTransversalProof

/-! # Rational stabilizers, unit transversals and the measure of the kernel -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction QuotientIntegration Function
open _root_.Topology

universe u v w r l n m

private theorem fixed_torus_element {T : Type v} [CommGroup T] {G : Type r} [Group G]
    (t : T →* G) (ht : Injective t) (σ : T ≃* T) (ρ : G ≃* G)
    (he : ∀ a, ρ (t a) = t (σ a)) (z : T) (b : G) (hb : t z * ρ b = b)
    (a : T) (h : G) (hh : ρ h = h) (ha : t a = b * h * b⁻¹) : σ a = a := by
  have h₁ : t a * b = b * h := by rw [ha, inv_mul_cancel_right]
  have h₂ := congrArg ρ h₁
  rw [map_mul, he, map_mul, hh] at h₂
  apply ht
  suffices t (σ a) * b = t a * b from mul_right_cancel this
  calc
    t (σ a) * b = t (σ a) * (t z * ρ b) := by rw [hb]
    _ = t z * (t (σ a) * ρ b) := by
      rw [← mul_assoc, ← map_mul, mul_comm (σ a), map_mul, mul_assoc]
    _ = t a * b := by rw [h₂, ← mul_assoc, hb, h₁]

private theorem stabilizer_equiv
    {A : Type u} [CommGroup A] [TopologicalSpace A]
    {T : Type v} [CommGroup T] [TopologicalSpace T]
    {H : Type w} [Group H] [TopologicalSpace H]
    {G : Type r} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : A →* T) (i : H →* G) (t : T →* G)
    (hf : IsEmbedding f) (hi : IsEmbedding i) (ht : IsClosedEmbedding t)
    (σ : T ≃* T) (ρ : G ≃* G)
    (hσ : ∀ a, σ a = a → ∃ x, f x = a) (hρ : ∀ h, ρ (i h) = i h)
    (he : ∀ a, ρ (t a) = t (σ a))
    (z : T) (b : G) (hb : t z * ρ b = b)
    (d : A →* H) (hd : DescendsConjugation f i t b d)
    (J : Subgroup H) (hJ : ∀ h, h ∈ J ↔ b * i h * b⁻¹ ∈ t.range) :
    d.range = J ∧ IsClosed (J : Set H) ∧ ∃ E : A ≃ₜ* J, ∀ a, (E a).val = d a := by
  let j := fun h => b * i h * b⁻¹
  have hj : IsEmbedding j := (Homeomorph.mulRight b⁻¹).isEmbedding.comp
    ((Homeomorph.mulLeft b).isEmbedding.comp hi)
  have hjd (a) : j (d a) = t (f a) := by
    change b * i (d a) * b⁻¹ = _
    rw [← hd, mul_inv_cancel_right]
  have hd' : IsEmbedding d := by
    apply hj.of_comp_iff.mp
    rw [show j ∘ d = t ∘ f from funext hjd]
    exact ht.isEmbedding.comp hf
  have hr : d.range = J := by
    ext h
    rw [hJ]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f a, (hjd a).symm⟩
    rintro ⟨a, ha⟩
    obtain ⟨x, hx⟩ := hσ a (fixed_torus_element t ht.injective σ ρ he z b hb a (i h) (hρ h) ha)
    exact ⟨x, hj.injective ((hjd x).trans ((congrArg t hx).trans ha))⟩
  have hclosed : IsClosed (J : Set H) := by
    rw [show (J : Set H) = j ⁻¹' Set.range t from Set.ext hJ]
    exact ht.isClosed_range.preimage hj.continuous
  let D := d.codRestrict J (fun a => hr ▸ (show d a ∈ d.range from ⟨a, rfl⟩))
  have hD : IsEmbedding D := IsEmbedding.subtypeVal.of_comp_iff.mp hd'
  have hs : Surjective D := by
    intro h
    obtain ⟨a, ha⟩ := show h.val ∈ d.range by rw [hr]; exact h.property
    exact ⟨a, Subtype.ext ha⟩
  let e := MulEquiv.ofBijective D ⟨hD.injective, hs⟩
  have hc : Continuous e.symm := by
    apply hD.continuous_iff.mpr
    rw [show D ∘ e.symm = id from funext e.apply_symm_apply]
    exact continuous_id
  exact ⟨hr, hclosed, { e with continuous_toFun := hD.continuous, continuous_invFun := hc },
    fun _ => rfl⟩

theorem rationalOrbitalModel : RationalOrbitalModelStatement.{u,v,w,r,l,n,m} := by
  intro A _ _ _ T _ _ H _ _ _ G _ _ _ f i t hf hi ht σ ρ hσ hρ he z b hb d hd Y _ y hy J
  obtain ⟨hr, hc, E, hE⟩ := stabilizer_equiv f i t hf hi ht σ ρ hσ hρ he z b hb d hd J hy
  refine ⟨hr, hc, E, hE, ?_⟩
  intro P _ X _ s δ hδ _ p M π hker him ho hM K U hU R hL q hq _ _ _ _ dg dt _ _ _ hB ν hν
  let φ := π.comp E.symm.toMulEquiv.toMonoidHom
  have hφ (a : A) : φ (E a) = π a := congrArg π (E.symm_apply_apply a)
  have hfix (h : P) : h ∈ φ.range ↔ h * p * (s h)⁻¹ = p := by
    have hmem : h ∈ φ.range ↔ h ∈ π.range := by
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨E.symm j, rfl⟩
      rintro ⟨a, rfl⟩
      exact ⟨E a, hφ a⟩
    rw [hmem, him]
    change s h = h ↔ _
    rw [mul_inv_eq_iff_eq_mul, mul_comm h p, mul_right_inj, eq_comm]
  let Q := q.trans (Set.equivOfEq hL)
  have hQ (j : J) (x x' : FixedTwist p δ) :
      φ j • x.val = x'.val ↔ j.val • (Q x).val = (Q x').val := by
    obtain ⟨a, rfl⟩ := E.surjective j
    rw [hφ, hE]
    exact hq a x x'
  have hp : E ⁻¹' (φ.ker : Set J) = (M : Set A) := by
    ext a
    change φ (E a) = 1 ↔ a ∈ M
    rw [hφ, ← hker]
    rfl
  have hI : E '' (M : Set A) = (φ.ker : Set J) := by
    rw [← hp, Set.image_preimage_eq _ E.surjective]
  have hO : IsOpen (φ.ker : Set J) := hI ▸ E.toHomeomorph.isOpenMap _ ho
  refine ⟨hc, unitTransversal P X s δ hδ p H Y y K U hU φ hfix Q hQ, hB, Measure.map E dt,
    isMulRightInvariant_map E dt, E.isHaarMeasure_map dt, hν, φ, hO, hI ▸ hM.image E.continuous,
    ?_, hfix, Q, hQ⟩
  unfold Measure.real
  have hm : Measurable (E : A → J) := E.continuous.measurable
  rw [Measure.map_apply hm hO.measurableSet, hp]

end Langlands.Ngo.Counting
