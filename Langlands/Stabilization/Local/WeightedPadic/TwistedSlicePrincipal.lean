import Langlands.Stabilization.Local.WeightedPadic.TwistedSliceTopology
import Langlands.HarmonicAnalysis.Distribution.PrincipalCharacter
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Covariant induction for a chart with disconnected stabilizer -/

noncomputable section
open Set Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
namespace Langlands.Stabilization.Local.WeightedPadic.SliceTopology
open HarmonicAnalysis Distribution ModularCharacter

section Measure
variable {B J : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [LocallyCompactSpace J] [MeasurableSpace J] [BorelSpace J]

/-- The modular character is trivial if it is trivial on an open finite-index subgroup. -/
theorem right_invariant (j : J →* B) (hj : IsOpenEmbedding j) (fin : Finite (B ⧸ j.range))
    (hr : ∀ μ : Measure J, [μ.IsHaarMeasure] → μ.IsMulRightInvariant)
    (ν : Measure B) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  have : (ν.comap j).IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) ν hj
  have : (ν.comap j).IsMulRightInvariant := hr _
  have trivialOn (g : J) : modularCharacter (j g) = 1 := by
    let K : TopologicalSpace.PositiveCompacts J := Classical.arbitrary _
    have hp : ν.comap j K ≠ 0 := (measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
    have hf : ν.comap j K ≠ ∞ := K.isCompact.measure_lt_top.ne
    have he : (· * j g) ⁻¹' (j '' (K : Set J)) = j '' ((· * g) ⁻¹' (K : Set J)) := by
      ext b
      constructor
      · rintro ⟨k,hk,h⟩
        change j k = b * j g at h
        exact ⟨k * g⁻¹, by simpa only [mem_preimage, inv_mul_cancel_right] using hk,
          by rw [map_mul, map_inv, h, mul_inv_cancel_right]⟩
      · rintro ⟨k,hk,rfl⟩
        exact ⟨k * g, hk, map_mul j _ _⟩
    have h := congrArg (fun μ : Measure B => μ (j '' (K : Set J)))
      (map_mul_right_eq_smul ν (j g))
    change ν.map (· * j g) (j '' (K : Set J)) = modularCharacter (j g) • ν (j '' (K : Set J)) at h
    rw [Measure.map_apply (measurable_mul_const _) (K.isCompact.image hj.continuous).measurableSet,
      he, ← hj.measurableEmbedding.comap_apply, ← hj.measurableEmbedding.comap_apply,
      ← Measure.map_apply (measurable_mul_const g) K.isCompact.measurableSet,
      map_mul_right_eq_self, nnreal_smul_coe_apply] at h
    exact ENNReal.coe_inj.mp ((ENNReal.mul_eq_right hp hf).mp h.symm)
  apply isMulRightInvariant_of_modularCharacter_eq_one _ ν
  intro b
  obtain ⟨n,hn,_,g,hg⟩ := j.range.exists_pow_mem_of_index_ne_zero j.range.index_ne_zero_of_finite b
  have h := trivialOn g
  rw [hg, map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp h

end Measure

universe u v
variable {G : Type u} {Y : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace Y] (C : Subgroup G)

/-- Transport the left conjugation action through the embedding of a slice. -/
lemma exists_lift {e : Y → G} (he : IsEmbedding e)
    (stable : ∀ c ∈ C, ∀ z ∈ range e, c⁻¹ * z * c ∈ range e) :
    ∃ β : C → Y ≃ₜ Y, Continuous (fun p : C × Y => β p.1 p.2) ∧
      ∀ c y, e (β c y) = c.val * e y * c.val⁻¹ := by
  have ex (c : C) (y : Y) : ∃ z, e z = c.val * e y * c.val⁻¹ := by
    simpa only [inv_inv, mem_range] using stable c.val⁻¹ (C.inv_mem c.property) (e y) (mem_range_self y)
  choose b hb using ex
  have hc : Continuous (fun p : C × Y => b p.1 p.2) := by
    rw [he.continuous_iff]
    simp only [Function.comp_def, hb]
    exact ((continuous_subtype_val.comp continuous_fst).mul (he.continuous.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst).inv
  have hcont (c : C) : Continuous (b c) := hc.comp (continuous_const.prodMk continuous_id)
  have hinv (c : C) (y : Y) : b c⁻¹ (b c y) = y := by
    apply he.injective
    rw [hb, hb, Subgroup.coe_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      inv_mul_cancel_right]
  refine ⟨fun c => ⟨⟨b c, b c⁻¹, hinv c, ?_⟩, hcont c, hcont _⟩, hc, hb⟩
  intro y
  simpa using hinv c⁻¹ y

variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

/-- Use opposite conjugators to turn the right action into the forward pullback
convention of the character. The map `ρ` restores the ambient coordinates. -/
theorem principal (descent : PrincipalCharacterStatement.{u,u,u,v})
    (hC : IsClosed (C : Set G)) (N : Subgroup C) (fin : Finite (C ⧸ N))
    (ω : G →* ℂˣ) (hω : IsLocallyConstant ω)
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (db : Measure C) [db.IsHaarMeasure] [db.IsMulRightInvariant]
    (a : Action G G) (ρ : G ≃ₜ G) (α : G → G ≃ₜ G)
    (ambient : ∀ g z, ρ (a.act (g⁻¹, z)) = α g (ρ z))
    (conj : ∀ g ∈ C, ∀ z, a.act (g,z) = g⁻¹ * z * g)
    {e : Y → G} (he : IsEmbedding e)
    (stable : ∀ c ∈ C, ∀ z ∈ range e, c⁻¹ * z * c ∈ range e)
    (transport : ∀ x ∈ range e, ∀ g, a.act (g, x) ∈ range e → g ∈ C)
    (ho : IsOpenMap fun p : G × Y => a.act (p.1, e p.2))
    (hc : IsClosed (a.tube (range e))) :
    ∃ (β : C → Y ≃ₜ Y) (L : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat Y),
      (∀ c y, e (β c y) = c.val * e y * c.val⁻¹) ∧ ∀ y : Y,
      let upstairs := fun T : Distribution G =>
        T ∈ supportedOn (range fun g => ρ (a.act (g, e y))) ∧
          ∀ g, pushforward (α g) T = (ω g : ℂ) • T
      let downstairs := fun S : Distribution Y =>
        S ∈ supportedOn (range fun c => β c y) ∧
          ∀ c ∈ N, pushforward (β c) S = (ω c.val : ℂ) • S
      (∀ S, downstairs S → upstairs (S.comp L)) ∧
      (∀ T, upstairs T → ∃ S, downstairs S ∧ T = S.comp L) := by
  have : LocallyCompactSpace C := hC.locallyCompactSpace
  have : SecondCountableTopology C := hC.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨β, hβ, eq⟩ := exists_lift C he stable
  have h1 (y : Y) : β 1 y = y := he.injective (by simp [eq])
  have hm (b c : C) (y : Y) : β (b * c) y = β b (β c y) := by
    apply he.injective
    simp only [eq, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
  let π (p : G × Y) := ρ (a.act (p.1⁻¹, e p.2))
  have hp : Continuous π := ρ.continuous.comp (a.continuous.comp
    (continuous_fst.inv.prodMk (he.continuous.comp continuous_snd)))
  have hop : IsOpenMap π := ρ.isOpenMap.comp
    (ho.comp ((Homeomorph.inv G).isOpenMap.prodMap (Homeomorph.refl Y).isOpenMap))
  have hcp : IsClosed (range π) := by
    have h : range π = ρ '' a.tube (range e) := by
      ext z
      constructor
      · rintro ⟨⟨g, y⟩, rfl⟩
        exact ⟨_, ⟨(g⁻¹,e y), ⟨trivial, mem_range_self _⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨g,x⟩, ⟨_,y,rfl⟩, rfl⟩, rfl⟩
        exact ⟨(g⁻¹,y), by simp [π]⟩
    rw [h]
    exact ρ.isClosedMap _ hc
  have ha (k g : G) (y : Y) : π (k * g, y) = α k (π (g,y)) := by
    change ρ (a.act ((k * g)⁻¹, e y)) = _
    rw [mul_inv_rev, a.mul, ambient]
  have hf (p q : G × Y) :
      π p = π q ↔ ∃ b : C, q = (p.1 * b.val, β b⁻¹ p.2) := by
    obtain ⟨g,y⟩ := p
    obtain ⟨k,z⟩ := q
    change ρ (a.act (g⁻¹, e y)) = ρ (a.act (k⁻¹, e z)) ↔
      ∃ b : C, (k,z) = (g * b.val, β b⁻¹ y)
    constructor
    · intro h
      have hz : a.act (g⁻¹ * k, e y) = e z := by rw [a.mul, ρ.injective h, a.act_inv']
      have hb := transport (e y) (mem_range_self y) (g⁻¹ * k) (hz.symm ▸ mem_range_self z)
      refine ⟨⟨_, hb⟩, Prod.ext (mul_inv_cancel_left g k).symm (he.injective ?_)⟩
      rw [conj _ hb] at hz
      simpa only [eq, Subgroup.coe_inv, inv_inv] using hz.symm
    · rintro ⟨b,hb⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
      have h : e (β b⁻¹ y) = a.act (b.val, e y) := by
        rw [eq, Subgroup.coe_inv, inv_inv, conj _ b.property]
      rw [h, ← a.mul, mul_inv_rev, mul_inv_cancel_left]
  obtain ⟨L,hL⟩ := descent G C G Y dg db C.subtype (IsClosed.isClosedEmbedding_subtypeVal hC)
    N fin ω hω α β hβ h1 hm π hp hop hcp ha hf
  refine ⟨β,L,eq,fun y => ?_⟩
  have horb : (range fun g => π (g,y)) = range fun g => ρ (a.act (g, e y)) := by
    ext t
    exact ⟨by rintro ⟨g,rfl⟩; exact ⟨g⁻¹,rfl⟩,
      by rintro ⟨g,rfl⟩; exact ⟨g⁻¹,by simp [π]⟩⟩
  have h := hL y
  dsimp only at h
  rw [horb] at h
  exact h

end Langlands.Stabilization.Local.WeightedPadic.SliceTopology
