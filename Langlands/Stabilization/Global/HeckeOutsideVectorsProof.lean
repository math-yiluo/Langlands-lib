import Langlands.Stabilization.Global.HeckeOutsideVectors

/-! # Compact averaging and exhaustion of the positive expansion -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
open Langlands.Stabilization.Ordinary.Spectral Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Global
universe u i r k z d a₁ b₁ c₁ y

private theorem average_ne_zero {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    {V : Type z} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (ρ : K →* (V →L[ℂ] V)) (x : V) (hx : x ≠ 0)
    (hc : Continuous fun g => ρ g x) (h : ∀ g, ‖ρ g x - x‖ < ‖x‖ / 2) :
    ∃ y : V, y ≠ 0 ∧ ∀ g, ρ g y = y := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let ν : Measure K := Measure.haar
  have hi : Integrable (fun g => ρ g x) ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ g, ρ g x ∂ν, ?_, fun g => ?_⟩
  · intro hz
    have hb : ‖∫ g, (ρ g x - x) ∂ν‖ ≤ (‖x‖ / 2) * ν.real Set.univ :=
      norm_integral_le_of_norm_le_const (.of_forall fun g => (h g).le)
    rw [integral_sub hi (integrable_const x), hz, zero_sub, norm_neg, integral_const,
      norm_smul, Real.norm_of_nonneg measureReal_nonneg] at hb
    have hp : 0 < ν.real Set.univ := measureReal_univ_pos
    rw [mul_comm] at hb
    exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right (half_lt_self (norm_pos_iff.mpr hx)) hp)
  · rw [← (ρ g).integral_comp_comm hi, ← integral_mul_left_eq_self (fun k => ρ k x) g]
    exact integral_congr_ae (.of_forall fun k => congrArg (fun T : V →L[ℂ] V => T x)
      (map_mul ρ g k).symm)

private theorem eventually_fixed {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {M : HaarData (AdelicGroupPoints F G)}
    {Q : Submodule ℂ (AdelicGroupPoints F G → ℂ)}
    (R : TestAction.{z} M Q) (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (hR : Nontrivial R.V) (hL : D.CompatibleLevels L) :
    ∀ᶠ S : Finset (Place F) in atTop, (∀ v, Sum.inl v ∈ S) →
      ∀ {τ : HeckeData.Symmetries F G} (B : D.ProductAt τ S),
        (∀ p ∉ finitePlacesIn S, B.K p ≤ L p) → ∃ x : R.V, x ≠ 0 ∧ R.Fixed B.outsideUnits x := by
  obtain ⟨S₀, h₀⟩ := hL
  obtain ⟨x, hx⟩ := exists_ne (0 : R.V)
  have hc : Continuous fun g => R.π g x := R.continuous.comp (continuous_id.prodMk continuous_const)
  let U := {g | ‖R.π g x - x‖ < ‖x‖ / 2}
  have ho : IsOpen U := isOpen_lt (hc.sub continuous_const).norm continuous_const
  have h1 : 1 ∈ U := by
    change ‖R.π 1 x - x‖ < ‖x‖ / 2
    simpa using half_pos (norm_pos_iff.mpr hx)
  filter_upwards [eventually_ge_atTop (S₀.image (Sum.inr : FinitePlace F → Place F)),
    eventually_away_mem (D.compact_finite.image (ofFinite F G).continuous) ho h1]
    with S hS hU ha τ B hB
  let K := outsideLevel D.Kf S
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_outsideLevel D.compact_finite ha)
  let ρ := R.π.comp ((awaySubgroup F G S).subtype.comp K.subtype)
  have hc' : Continuous fun g : K => ρ g x :=
    hc.comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨y, hy, hfix⟩ := average_ne_zero ρ x hx hc' fun k =>
    hU k.val.val ⟨finite F G k.val.val, k.property, ofFinite_away ha k.val⟩ k.val.property
  refine ⟨y, hy, fun g hg => ?_⟩
  have ht := (mem_awayKernel F G S g).mp hg.1
  have hw : g ∈ awaySubgroup F G S := (mem_awaySubgroup F G S).mpr ht
  have hm : g ∈ outside (G := G) L S₀ := by
    refine ⟨?_, fun p hp => ht _ (hS (Finset.mem_image_of_mem _ hp)), fun p _ => ?_⟩
    · have he : ofFinite F G (finite F G g) = g := ofFinite_away ha ⟨g, hw⟩
      rw [← he, infinite_ofFinite]
    · by_cases hp : p ∈ finitePlacesIn S
      · rw [ht _ (Finset.mem_preimage.mp hp)]
        exact (L p).one_mem
      · exact hB p hp (hg.2 p hp)
  exact hfix ⟨⟨g, hw⟩, h₀ g hm⟩

theorem heckeOutsideVectors : HeckeOutsideVectorsStatement.{u,i,r,k,z,d,a₁,b₁,c₁,y} := by
  intro F _ _ G _ D
  refine ⟨fun R L hR hL => eventually_fixed R L hR hL, ?_⟩
  intro W _ _ L a A E level P hl h l V
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_fixed (E.rep l) (level (E.coord l)) (E.irreducible l).1 (hl _))
  obtain ⟨K, hP, hV, ⟨t⟩, he, hle⟩ := h (E.coord l) (V ∪ T)
  refine ⟨K, hP, Finset.subset_union_left.trans hV, ?_⟩
  obtain ⟨x, hx, hfix⟩ := hT K.S (Finset.subset_union_right.trans hV) K.B.infinity
    (K.B.target ⟨_, he⟩) hle
  exact of_not_not fun hn => hx (t.noFixed l hn he x hfix)

end Langlands.Stabilization.Global
