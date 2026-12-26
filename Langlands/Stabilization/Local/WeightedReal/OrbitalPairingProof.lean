import Langlands.Stabilization.Local.WeightedReal.OrbitalPairing
import Langlands.Stabilization.Local.WeightedReal.OrbitalSpanProof
import Langlands.Stabilization.Local.WeightedReal.OrbitalIndependenceProof
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

/-! # Proof of the orbital pairing on `D_orb ⊗ Mes(G)*` -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.HarmonicAnalysis TensorProduct
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w x

section Orbital

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {X : Type v} (B : TwistedSpace G X)

/-- Conjugation and change of Haar measures together. If `e : H ≃ K` is
conjugation by `y`, from a subgroup of the centralizer of `p` to a subgroup
of the centralizer of `y⁻¹ p y`, the orbital integral at `y⁻¹ p y` for the
measures `dg'`, `m'` is `c(dg', dg) / c(m'.dh, e_* m.dh)` times `ω(y)⁻¹` times
the orbital integral at `p` for `dg`, `m`. -/
theorem orbital_conj_haar {p : X} {y : G} {H K : Subgroup G} (h : H ≤ B.centralizer p)
    (k : K ≤ B.centralizer (B.conj y p)) (e : H ≃ₜ* K)
    (he : ∀ a : H, (e a : G) = y⁻¹ * (a : G) * y) {dg dg' : Measure G} [dg.IsHaarMeasure]
    [dg'.IsHaarMeasure] (m : OrbitMeasure dg H) (m' : OrbitMeasure dg' K) (ω : G →* ℂˣ)
    (f : X → ℂ) :
    orbital B (B.conj y p) k m' ω f =
      ((haarScalarFactor dg' dg : ℂ) / haarScalarFactor m'.dh (m.dh.map e)) *
        ((((ω y)⁻¹ : ℂˣ) : ℂ) * orbital B p h m ω f) := by
  have : LocallyCompactSpace K := m'.closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
  have : (m.dh.map e).IsMulRightInvariant := isMulRightInvariant_of_haar m'.dh (m.dh.map e)
  let n : OrbitMeasure dg K :=
    { closed := m'.closed
      dh := m.dh.map e
      ν := (haarScalarFactor dg dg' / haarScalarFactor (m.dh.map e) m'.dh) • m'.ν
      compat := m'.compat.of_haar_change }
  have hm : MeasurePreserving e m.dh n.dh := e.continuous.measurable.measurePreserving m.dh
  rw [HaarLine.orbital_haar_change B (B.conj y p) k n m' ω f,
    (orbitalCharacter B p y H K h k dg m n e he hm ω f).1]

end Orbital

section Forms

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v}
  (B : TwistedSpace G X) (N : X → Subgroup G) (hN : ∀ p, N p ≤ B.centralizer p)
  (ω : G →* ℂˣ) {V : Type w} [AddCommGroup V] [Module ℂ V] (ev : V →ₗ[ℂ] (X → ℂ))
  (hint : ∀ (t : OrbitalDatum N) (f : V),
    Integrable (weightedOrbit B t.point (hN t.point) ω (ev f)) t.orbit.ν)

theorem orbitalForm_apply (t : OrbitalDatum N) (f : V) :
    orbitalForm B N hN ω ev hint t f = orbital B t.point (hN t.point) t.orbit ω (ev f) :=
  rfl

/-- An orbital form vanishes on tests vanishing on the conjugacy class of its
point. -/
theorem orbitalForm_eq_zero (t : OrbitalDatum N) (f : V)
    (hf : ∀ q : X, B.IsConjugate ⊤ t.point q → ev f q = 0) :
    orbitalForm B N hN ω ev hint t f = 0 := by
  have h0 : weightedOrbit B t.point (hN t.point) ω (ev f) = 0 := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a =>
        change (ω a : ℂ) * ev f (B.conj a t.point) = 0
        rw [hf _ ⟨a, Subgroup.mem_top a, rfl⟩, mul_zero]
    · rfl
  rw [orbitalForm_apply]
  unfold orbital
  rw [h0]
  exact integral_zero _ _

end Forms

/-- The pairing of MW V.1.3 on `D_orb ⊗ Mes(G)*`. With a fixed Haar measure
`μ₀`, the map is the descent `L` of `t ↦ c(μ₀, dg_t)⁻¹ J_t` to the span of
the orbital forms, composed with the coordinate `D_orb ⊗ Mes(G)* ≃ D_orb`
of `μ₀`. Uniqueness holds because the tensors `O_t ⊗ dg_t*` span. -/
theorem orbitalPairing {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X]
    (B : TwistedSpace G X) (N : X → Subgroup G) (hN : ∀ p, N p ≤ B.centralizer p)
    (ω : G →* ℂˣ) {V : Type w} [AddCommGroup V] [Module ℂ V] (ev : V →ₗ[ℂ] (X → ℂ))
    (hint : ∀ (t : OrbitalDatum N) (f : V),
      Integrable (weightedOrbit B t.point (hN t.point) ω (ev f)) t.orbit.ν)
    {Q : Type x} [AddCommGroup Q] [Module ℂ Q]
    (J : (p : X) → (dh : Measure (N p)) → [dh.IsHaarMeasure] → Q) :
    OrbitalPairingStatement B N hN ω ev hint J := by
  intro hB hlc hNe hdet hO hJh hJc hJz
  classical
  set O := orbitalForm B N hN ω ev hint with hOdef
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ : Measure G, μ.IsHaarMeasure := ⟨haar, inferInstance⟩
  let J' : OrbitalDatum N → Q := fun t =>
    ((haarScalarFactor μ₀ t.dg : ℂ))⁻¹ • J t.point t.orbit.dh
  have hr : Equivalence (fun t s : OrbitalDatum N => B.IsConjugate ⊤ t.point s.point) :=
    ⟨fun t => (isConjugate_equivalence B ⊤).refl _,
      fun h => (isConjugate_equivalence B ⊤).symm h,
      fun h h' => (isConjugate_equivalence B ⊤).trans h h'⟩
  have hc : ∀ t s : OrbitalDatum N, B.IsConjugate ⊤ t.point s.point →
      ∃ c : ℂ, O s = c • O t ∧ J' s = c • J' t := by
    rintro ⟨p, dgt, mt⟩ ⟨q, dgs, ms⟩ ⟨y, -, hy⟩
    dsimp only at hy
    subst hy
    obtain ⟨e, he⟩ := hNe p y
    have hm : MeasurePreserving e mt.dh (mt.dh.map e) :=
      e.continuous.measurable.measurePreserving mt.dh
    refine ⟨((haarScalarFactor dgs dgt : ℂ) / haarScalarFactor ms.dh (mt.dh.map e)) *
      (((ω y)⁻¹ : ℂˣ) : ℂ), ?_, ?_⟩
    · refine LinearMap.ext fun f => ?_
      rw [LinearMap.smul_apply, smul_eq_mul]
      change orbital B (B.conj y p) (hN _) ms ω (ev f) = _ * orbital B p (hN p) mt ω (ev f)
      rw [orbital_conj_haar B (hN p) (hN _) e he mt ms ω (ev f), mul_assoc]
    · change ((haarScalarFactor μ₀ dgs : ℂ))⁻¹ • J (B.conj y p) ms.dh =
        _ • (((haarScalarFactor μ₀ dgt : ℂ))⁻¹ • J p mt.dh)
      rw [hJh (B.conj y p) (mt.dh.map e) ms.dh, hJc p y e he mt.dh (mt.dh.map e) hm]
      simp only [smul_smul]
      congr 1
      have h1 : (haarScalarFactor μ₀ dgt : ℂ) =
          haarScalarFactor μ₀ dgs * haarScalarFactor dgs dgt := by
        rw [haarScalarFactor_eq_mul μ₀ dgs dgt]
        push_cast
        ring
      have h2 : (haarScalarFactor dgs dgt : ℂ) ≠ 0 := by
        exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure dgs dgt).ne'
      have h3 : (haarScalarFactor μ₀ dgs : ℂ) ≠ 0 := by
        exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure μ₀ dgs).ne'
      have h4 : (haarScalarFactor ms.dh (mt.dh.map e) : ℂ) ≠ 0 := by
        exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure ms.dh (mt.dh.map e)).ne'
      rw [h1]
      field_simp
  have hind : ∀ (s : Finset (OrbitalDatum N)) (a : OrbitalDatum N → ℂ),
      (s : Set (OrbitalDatum N)).Pairwise
        (fun t u => ¬ B.IsConjugate ⊤ t.point u.point) →
      ∑ t ∈ s, a t • O t = 0 → ∀ t ∈ s, a t • O t = 0 :=
    orbitalIndependence B ⊤ (fun f => ev f) (fun t => t.point) O hB (fun t => hlc t.point)
      (fun t f hf => orbitalForm_eq_zero B N hN ω ev hint t f hf)
      (fun t hOt U hU => by
        by_cases hω : B.centralizer t.point ≤ ω.ker
        · exact hdet t hω U hU
        · exact absurd (hO t hω) hOt)
  have hz : ∀ t : OrbitalDatum N, O t = 0 → J' t = 0 := by
    intro t ht
    by_cases hω : B.centralizer t.point ≤ ω.ker
    · obtain ⟨f, -, hf⟩ := hdet t hω Set.univ Filter.univ_mem
      exact absurd (by rw [ht]; rfl) hf
    · change ((haarScalarFactor μ₀ t.dg : ℂ))⁻¹ • J t.point t.orbit.dh = 0
      rw [hJz t.point t.orbit.dh hω, smul_zero]
  obtain ⟨L, hL, -⟩ := spanDescent _ O J' hr hc hind hz
  let Φ₀ : orbitalSpan O ⊗[ℂ] HaarLine.Dual G →ₗ[ℂ] Q :=
    L ∘ₗ (HaarLine.distCoord G (orbitalSpan O) μ₀).toLinearMap
  have hΦ₀ : ∀ t : OrbitalDatum N,
      Φ₀ (⟨O t, mem_orbitalSpan O t⟩ ⊗ₜ HaarLine.dualVec G t.dg) = J t.point t.orbit.dh := by
    intro t
    have hne : (haarScalarFactor μ₀ t.dg : ℂ) ≠ 0 := by
      exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure μ₀ t.dg).ne'
    change L (HaarLine.distCoord G (orbitalSpan O) μ₀
      (⟨O t, mem_orbitalSpan O t⟩ ⊗ₜ HaarLine.dualVec G t.dg)) = _
    rw [HaarLine.distCoord_tmul, HaarLine.dualVec_apply, HaarLine.coord_vec, map_smul, hL t]
    change (haarScalarFactor μ₀ t.dg : ℂ) •
      (((haarScalarFactor μ₀ t.dg : ℂ))⁻¹ • J t.point t.orbit.dh) = _
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  refine ⟨Φ₀, hΦ₀, fun Φ hΦ => ?_⟩
  refine TensorProduct.ext' fun d l => ?_
  have key : Φ ∘ₗ (TensorProduct.mk ℂ _ _).flip l = Φ₀ ∘ₗ (TensorProduct.mk ℂ _ _).flip l := by
    refine LinearMap.ext_on (Submodule.span_span_coe_preimage (R := ℂ) (s := Set.range O)) ?_
    rintro ⟨x, hx⟩ ⟨t, rfl⟩
    obtain ⟨c, rfl⟩ := HaarLine.exists_smul_dualVec_eq G t.dg l
    change Φ (⟨O t, hx⟩ ⊗ₜ (c • HaarLine.dualVec G t.dg)) =
      Φ₀ (⟨O t, hx⟩ ⊗ₜ (c • HaarLine.dualVec G t.dg))
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    exact congrArg (c • ·) ((hΦ t).trans (hΦ₀ t).symm)
  exact LinearMap.congr_fun key d

end Langlands.Stabilization.Local.WeightedReal
