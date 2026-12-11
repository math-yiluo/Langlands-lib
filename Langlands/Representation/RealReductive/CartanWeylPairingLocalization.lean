import Langlands.Representation.RealReductive.CartanLeviClassGeometry
import Langlands.Representation.RealReductive.CartanWeylCharacterPairing

/-! # Localization of the Weyl character pairing to the attaching Cartan -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Set
open scoped Langlands.RealReductive

open private conjSubalgebra_mul from
  Langlands.Representation.RealReductive.CartanFrameCompact

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔟 𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- Conjugate Cartan subgroups have the same regular conjugate set. -/
theorem cartanRegularConjugates_eq_of_map_cartanSubgroup (a : R.zeroGroup)
    (ha : (R.cartanSubgroup 𝔟).map (MulAut.conj a).toMonoidHom = R.cartanSubgroup 𝔥) :
    R.cartanRegularConjugates 𝔟 = R.cartanRegularConjugates 𝔥 := by
  ext g
  constructor
  · rintro ⟨x, b, hb, rfl⟩
    let c := a * (b : R.zeroGroup) * a⁻¹
    have hc : c ∈ R.cartanSubgroup 𝔥 :=
      ha ▸ Subgroup.mem_map_of_mem (MulAut.conj a).toMonoidHom b.property
    have hreg : R.IsRegular (c : G) := by
      simpa only [c, Subgroup.coe_mul, Subgroup.coe_inv] using
        (R.isRegular_conjugate_iff (a : G) (b : G)).mpr hb
    refine ⟨a * x, ⟨c, hc⟩, hreg, ?_⟩
    change (a * x)⁻¹ * c * (a * x) = x⁻¹ * (b : R.zeroGroup) * x
    dsimp [c]
    group
  · rintro ⟨x, c, hc, rfl⟩
    have hmem : (c : R.zeroGroup) ∈ (R.cartanSubgroup 𝔟).map (MulAut.conj a).toMonoidHom :=
      ha.symm ▸ c.property
    obtain ⟨b, hb, he⟩ := hmem
    change a * b * a⁻¹ = (c : R.zeroGroup) at he
    have hreg : R.IsRegular (b : G) := by
      apply (R.isRegular_conjugate_iff (a : G) (b : G)).mp
      simpa only [← Subgroup.coe_inv, ← Subgroup.coe_mul, he] using hc
    refine ⟨a⁻¹ * x, ⟨b, hb⟩, hreg, ?_⟩
    change (a⁻¹ * x)⁻¹ * b * (a⁻¹ * x) = x⁻¹ * (c : R.zeroGroup) * x
    rw [← he]
    group

private theorem exists_finset_cartanRegularConjugates (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) :
    ∃ S : Finset (Set R.zeroGroup), R.cartanRegularConjugates 𝔥 ∈ S ∧
      (∀ s ∈ S, ∃ 𝔟, R.IsThetaStableCartan 𝔟 ∧ R.cartanRegularConjugates 𝔟 = s) ∧
      (⋃ s : ↥S, (s : Set R.zeroGroup)) = {g : R.zeroGroup | R.IsRegular (g : G)} := by
  classical
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  obtain ⟨A, hA, hRep⟩ := R.exists_finset_cartanSubalgebra_conj hI
  choose a ha using fun i : ↥A => R.exists_thetaStableCartan_conj hI (hA i i.property)
  let b (i : ↥A) := R.conjSubalgebra (a i : G) i
  let S := insert (R.cartanRegularConjugates 𝔥)
    (Finset.univ.image (fun i : ↥A => R.cartanRegularConjugates (b i)))
  have hmem : R.cartanRegularConjugates 𝔥 ∈ S := Finset.mem_insert_self _ _
  have hb (s : ↥S) : ∃ 𝔠, R.IsThetaStableCartan 𝔠 ∧ R.cartanRegularConjugates 𝔠 = s.val := by
    rcases Finset.mem_insert.mp s.property with hs | hs
    · exact ⟨𝔥, h𝔥, hs.symm⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
      exact ⟨b i, ha i, hi⟩
  refine ⟨S, hmem, fun s hs => hb ⟨s, hs⟩, ?_⟩
  ext g
  rw [mem_iUnion]
  constructor
  · rintro ⟨s, hg⟩
    obtain ⟨𝔠, _, hEq⟩ := hb s
    rw [← hEq] at hg
    obtain ⟨x, h, hh, rfl⟩ := hg
    simpa only [mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      (R.isRegular_conjugate_iff (x : G)⁻¹ (h : G)).mpr hh
  · intro hg
    let 𝔠 := R.fixedSubalgebra (g : G)
    obtain ⟨i, hi, k, hk⟩ :=
      hRep 𝔠 (R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR hg)
    let j : ↥A := ⟨i, hi⟩
    have he : R.conjSubalgebra ((a j * k : R.zeroGroup) : G) 𝔠 = b j := by
      change R.conjSubalgebra ((a j : G) * (k : G)) 𝔠 = b j
      rw [conjSubalgebra_mul, hk]
    have hmap : (R.cartanSubgroup 𝔠).map (MulAut.conj (a j * k)).toMonoidHom =
        R.cartanSubgroup (b j) := by
      rw [← R.cartanSubgroup_conjSubalgebra, he]
    have hEq := R.cartanRegularConjugates_eq_of_map_cartanSubgroup _ hmap
    refine ⟨⟨R.cartanRegularConjugates (b j), Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩, ?_⟩
    change g ∈ R.cartanRegularConjugates (b j)
    rw [← hEq]
    exact ⟨1, ⟨g, R.mem_cartanSubgroup_fixedSubalgebra g⟩, hg, by simp⟩

private theorem exists_cartanCompatibleMeasure (hR : R.IsConnectedRealPoints)
    (h𝔟 : R.IsCartanSubalgebra 𝔟) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ (μH : Measure (R.cartanSubgroup 𝔟)) (_ : μH.IsHaarMeasure)
      (_ : IsMulRightInvariant μH) (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔟))),
      IsCompatible (R.cartanSubgroup 𝔟) μ μH ν := by
  let H := R.cartanSubgroup 𝔟
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hHc : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔟
  have : LocallyCompactSpace H := hHc.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : SecondCountableTopology (LeftQuotient H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
  have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hHc
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  let μH : Measure H := Measure.haar
  have : μH.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure H).IsHaarMeasure
  have : IsMulRightInvariant μH := ⟨fun g => by
    have he : (fun x : H => x * g) = fun x => g * x := funext fun x =>
      Subtype.ext (R.commute_of_mem_cartanSubgroup hR h𝔟 x.2 g.2).eq
    rw [he, map_mul_left_eq_self]⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hHc μ μH
  exact ⟨μH, inferInstance, inferInstance, ν, hν⟩

/-- When larger split-rank orbital integrals vanish, only the attaching Cartan class
contributes to the induced regular character pairing. -/
theorem integral_mul_regularCharacter_eq_setIntegral_cartanRegularConjugates
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (P : ParabolicPair R)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {π : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ f : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ)
    (hInt : Integrable (fun g => f g * Θ g) μ)
    (hSupport : ∀ᵐ g : R.zeroGroup ∂μ, R.IsRegular (g : G) →
      (∀ x : G, x * (g : G) * x⁻¹ ∉ P.leviSubgroup) → Θ g = 0)
    (hHigher : ∀ 𝔟 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔟 →
      R.splitRank 𝔥 < R.splitRank 𝔟 →
      ∀ (μH : Measure (R.cartanSubgroup 𝔟)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
        (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔟))),
        IsCompatible (R.cartanSubgroup 𝔟) μ μH ν →
        ∀ h : R.cartanSubgroup 𝔟, R.IsRegular (h : G) →
          cartanOrbitalIntegral 𝔟 ν (h : R.zeroGroup) f = 0) :
    (∫ g, f g * Θ g ∂μ) = ∫ g in R.cartanRegularConjugates 𝔥, f g * Θ g ∂μ := by
  classical
  obtain ⟨S, hMem, hRep, hCover⟩ := exists_finset_cartanRegularConjugates hR h𝔥
  let t : ↥S := ⟨R.cartanRegularConjugates 𝔥, hMem⟩
  choose b hb hSet using fun i : ↥S => hRep i i.property
  have hMeas (i : ↥S) : MeasurableSet i.val :=
    hSet i ▸ R.measurableSet_cartanRegularConjugates (b i)
  have hDis : Pairwise fun i j : ↥S => Disjoint i.val j.val := by
    intro i j hij
    rw [← hSet i, ← hSet j]
    apply R.disjoint_cartanRegularConjugates hR (hb i).1 (hb j).1
    intro a ha
    apply hij
    apply Subtype.ext
    rw [← hSet i, ← hSet j]
    exact R.cartanRegularConjugates_eq_of_map_cartanSubgroup a ha
  have hZero (i : ↥S) (hi : i ≠ t) : ∫ g in i.val, f g * Θ g ∂μ = 0 := by
    rw [← hSet i]
    by_cases hr : R.splitRank 𝔥 < R.splitRank (b i)
    · obtain ⟨μH, hH, hRight, ν, hComp⟩ := exists_cartanCompatibleMeasure hR (hb i).1 μ
      rw [R.setIntegral_cartanRegularConjugates_mul_regularCharacter hR (hb i) hχ hΘ hComp hInt]
      suffices h : (∫ h : R.cartanSubgroup (b i),
          ((|R.weylDiscriminant (h : G)| : ℝ) : ℂ) * cartanOrbitalIntegral (b i) ν (h : R.zeroGroup) f *
            Θ h ∂μH) = 0 by rw [h, mul_zero]
      rw [← integral_zero (R.cartanSubgroup (b i)) ℂ]
      apply integral_congr_ae
      filter_upwards with h
      by_cases hh : R.IsRegular (h : G)
      · rw [hHigher (b i) (hb i) hr μH ν hComp h hh, mul_zero, zero_mul]
      · have hD : R.weylDiscriminant (h : G) = 0 := not_not.mp hh
        simp [hD]
    · apply R.setIntegral_cartanRegularConjugates_eq_zero_of_not_conj_into_levi P hSupport _ f
      intro h hh x hx
      have hGeo := splitRank_le_and_conj_of_conj_mem_levi hR (hb i) h𝔥 P hSplit hh x hx
      obtain ⟨a, ha, _⟩ := hGeo.2 (le_antisymm hGeo.1 (le_of_not_gt hr))
      have hMap : (R.cartanSubgroup (b i)).map (MulAut.conj a).toMonoidHom = R.cartanSubgroup 𝔥 := by
        rw [← R.cartanSubgroup_conjSubalgebra, ha]
      apply hi
      apply Subtype.ext
      rw [← hSet i]
      exact R.cartanRegularConjugates_eq_of_map_cartanSubgroup a hMap
  calc
    (∫ g, f g * Θ g ∂μ) = ∫ g in ⋃ i : ↥S, i.val, f g * Θ g ∂μ := by
      rw [hCover]
      exact integral_eq_setIntegral (R.ae_isRegular_zeroGroup hR μ) _
    _ = ∑ i : ↥S, ∫ g in i.val, f g * Θ g ∂μ :=
      integral_iUnion_fintype hMeas hDis (fun _ => hInt.integrableOn)
    _ = ∫ g in t.val, f g * Θ g ∂μ :=
      Finset.sum_eq_single t (fun i _ hi => hZero i hi) (fun h => (h (Finset.mem_univ _)).elim)

end Langlands.RealReductive.RealReductiveGroup
