import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCellMeasure
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalInduction

/-! # Nonvanishing Jacquet families for a minimal refinement -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P B : ParabolicPair R} {Q : ParabolicPair P.zeroLevi}

/-- A minimal parabolic pair of the zero Levi gives a minimal pair by refinement. -/
theorem minimal_refinement (hQ : Q.IsMinimal) : (P.refinement Q).IsMinimal := by
  intro X hX hd hc
  rw [P.refinement_splitPart] at hc ⊢
  have hL : X ∈ P.leviLie := P.mem_leviLie.mpr
    ⟨hX, fun H hH => (hc H (Submodule.mem_sup_right hH)).symm⟩
  have hZ := P.mem_zeroLevi_lieAlgebra.mpr (P.sub_splitProj_mem_zeroLeviLieAlgebra hL)
  have hp := P.splitProj_mem X
  refine Submodule.mem_sup.mpr ⟨_, hQ _ hZ ?_ ?_, _, hp, sub_add_cancel _ _⟩
  · rw [P.zeroLevi_dagger, map_sub, hd, P.dagger_eq _ hp]
  · intro H hH
    have hH' := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp (Q.splitPart_le hH)).1
    exact (show Commute H X from hc H (Submodule.mem_sup_left hH)).sub_right
      ((P.mem_leviLie.mp hH').2 _ hp)

variable [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}

theorem GenericCell.trivial_of_minimal (hc : GenericCell B P c χ) (hP : P.IsMinimal)
    (m : P.zeroLeviSubgroup) (n : U) (hn : (n : G) = c.long * (m : G) * c.long⁻¹) :
    m = 1 ∧ n = 1 := by
  have hm := (hc.radical m.val).mp (hn ▸ n.property)
  have hk := P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP m.property
  have he : R.cartan m.val = m.val := R.toUnits_injective
    ((R.toUnits_cartan m.val).trans ((R.mem_maximalCompact_iff_cartanUnits m.val).mp hk))
  have ho := Wall.cartan_radical (P := B) (g := m.val) (by rwa [SmoothModel.radical, B.coverN_id])
  rw [he] at ho
  have h1 := B.eq_one_of_radicals hm ho
  exact ⟨Subtype.ext h1, Subtype.ext (by rw [hn, h1, mul_one, mul_inv_cancel]; rfl)⟩

theorem GenericCell.smooth_of_minimal (hc : GenericCell B P c χ) (hP : P.IsMinimal)
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) :
    SmoothWhittaker c χ σ ℓ.toLinearMap where
  continuous := by
    refine ⟨(normSeminorm ℂ ℂ).comp ℓ.toLinearMap, ℓ.continuous.norm, {[]}, 1, ?_⟩
    intro v
    simp only [Finset.sum_singleton, iteratedLieDerivativeFrechet_nil, one_mul]
    exact le_rfl
  nonzero := smooth_witness (π := σ) P.zeroLevi hℓ
  equivariant m n hn v _ := by
    obtain ⟨rfl, rfl⟩ := hc.trivial_of_minimal hP m n hn
    simp
    rfl

theorem GenericCell.family_of_minimal [BorelSpace G] (hc : GenericCell B P c χ)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    {ℓ : σ.Space →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) :
    ∃ Ω, EntireJacquet c χ σ ℓ.toLinearMap Ω ∧ ∀ x, Ω x ≠ 0 :=
  h B P c χ σ _ hc (cuspidal_of_minimal hP) hu (discreteSeries_of_minimal hP hu hi)
    (hc.smooth_of_minimal hP hℓ)

variable {V : Subgroup P.zeroLeviSubgroup} {ψ : V →* ℂˣ} {a : JacquetCell V} {d : JacquetCell U}

/-- The three generic cells of a minimal refinement with compatible representatives
and character on the inner domain. -/
structure MinimalCells (Q : ParabolicPair P.zeroLevi) (a : JacquetCell V) (c d : JacquetCell U)
    (ψ : V →* ℂˣ) (χ : U →* ℂˣ) : Prop where
  minimal : Q.IsMinimal
  inner : ∃ B, GenericCell B Q a ψ
  outer : ∃ B, GenericCell B P c χ
  full : ∃ B, GenericCell B (P.refinement Q) d χ
  long : d.long = c.long * (a.long : G)
  character : ∀ (y : a.domain) (n : U),
    (n : G) = c.long * ((y : P.zeroLeviSubgroup) : G) * c.long⁻¹ →
    χ n = ψ (Subgroup.inclusion a.le y)

namespace MinimalCells

variable (p : MinimalCells Q a c d ψ χ)

include p in
theorem opposites : CellProduct.Opposites Q a c d :=
  ⟨p.inner.choose_spec.opposite, p.outer.choose_spec.opposite, p.full.choose_spec.opposite, p.long⟩

include p in
theorem product : CellProduct a c d ψ χ := p.opposites.product p.character

variable [BorelSpace G] {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}

def fullCell : JacquetCell U := p.product.normalizedCell p.opposites

theorem full_generic : ∃ B, GenericCell B (P.refinement Q) p.fullCell χ :=
  ⟨_, p.product.generic_normalized p.opposites p.full.choose_spec⟩

set_option maxHeartbeats 1000000 in
include p in
theorem families (h : CuspidalJacquetExistence.{u,v,b}) (hu : σ.IsUnitary)
    (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0) :
    ∃ L Ω, (EntireJacquet a ψ σ ℓ.toLinearMap L ∧ ∀ x, L x ≠ 0) ∧
      (EntireJacquet p.fullCell χ (P.refinementCoefficient Q σ) ℓ.toLinearMap Ω ∧ ∀ z, Ω z ≠ 0) ∧
      ∀ x, Nonempty (JacquetStages c χ σ x (L x).val Ω) := by
  obtain ⟨_, ha⟩ := p.inner
  obtain ⟨_, hc⟩ := p.outer
  obtain ⟨_, hd⟩ := p.full
  have hM := minimal_refinement p.minimal
  obtain ⟨L, hL, hn⟩ := ha.family_of_minimal (σ := σ) h p.minimal hu hi hℓ
  obtain ⟨Ω, hΩ, hn'⟩ := p.full_generic.choose_spec.family_of_minimal
    (σ := P.refinementCoefficient Q σ) h hM
    (WeylLift.refinement_unitary hu) (WeylLift.refinement_irreducible hi) hℓ
  exact ⟨L, Ω, ⟨hL, hn⟩, ⟨hΩ, hn'⟩, p.product.jacquetStages_normalized p.opposites hc hu
    (ha.smooth_of_minimal (σ := σ) p.minimal hℓ)
    (hd.smooth_of_minimal (σ := P.refinementCoefficient Q σ) hM hℓ) hL hΩ⟩

end MinimalCells

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
