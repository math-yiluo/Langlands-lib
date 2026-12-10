import Langlands.Representation.RealReductive.DiscreteSeriesExistenceStatement
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # The compact Cartan criterion for a zero Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem mem_zeroLevi_lieZeroGroup (X : P.zeroLevi.lieAlgebra) :
    X ∈ P.zeroLevi.lieZeroGroup := by
  rw [P.zeroLevi.mem_lieZeroGroup_iff_exp, P.zeroLevi_zeroGroup_eq_top]
  exact Subgroup.mem_top _

private def zeroLeviCartanLieEquiv (hM : P.zeroLevi.IsInnerType) :
    (P.zeroLevi.zeroReductive hM).lieAlgebra ≃ₗ⁅ℝ⁆ P.zeroLeviLieAlgebra where
  toFun X := by
    have hX := (P.zeroLevi.mem_lieAlgebra_zeroReductive hM).mp X.property
    exact ⟨⟨X, (P.mem_zeroLevi_lieAlgebra.mp hX.choose).choose⟩,
      (P.mem_zeroLevi_lieAlgebra.mp hX.choose).choose_spec⟩
  invFun Y := by
    have hY := P.mem_zeroLevi_lieAlgebra.mpr ⟨Y.val.property, Y.property⟩
    exact ⟨Y, (P.zeroLevi.mem_lieAlgebra_zeroReductive hM).mpr
      ⟨hY, P.mem_zeroLevi_lieZeroGroup ⟨Y, hY⟩⟩⟩
  left_inv X := Subtype.ext rfl
  right_inv Y := Subtype.ext (Subtype.ext rfl)
  map_add' X Y := Subtype.ext (Subtype.ext rfl)
  map_smul' t X := Subtype.ext (Subtype.ext rfl)
  map_lie' {_ _} := Subtype.ext (Subtype.ext rfl)

private theorem isCartanSubalgebra_map_lieEquiv {L L' : Type*}
    [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
    (e : L ≃ₗ⁅ℝ⁆ L') (H : LieSubalgebra ℝ L) (hH : H.IsCartanSubalgebra) :
    (H.map e.toLieHom).IsCartanSubalgebra := by
  let eH := H.equivMapOfInjective e.toLieHom e.injective
  refine ⟨eH.nilpotent_iff_equiv_nilpotent.mp inferInstance, ?_⟩
  apply le_antisymm ?_ (LieSubalgebra.le_normalizer _)
  intro X hX
  obtain ⟨Y, rfl⟩ := e.surjective X
  refine ⟨Y, ?_, rfl⟩
  change Y ∈ H
  rw [← hH.self_normalizing, H.mem_normalizer_iff]
  intro Z hZ
  have hz : e Z ∈ H.map e.toLieHom := ⟨Z, hZ, rfl⟩
  obtain ⟨W, hW, hw⟩ := ((H.map e.toLieHom).mem_normalizer_iff (e Y)).mp hX (e Z) hz
  have he : e W = e ⁅Y, Z⁆ := hw.trans (e.map_lie Y Z).symm
  exact (e.injective he) ▸ hW

/-- The compact Cartan criterion for the norm-one group of the zero Levi
implies cuspidality of the parabolic pair. -/
def ZeroLeviCuspidalityStatement : Prop :=
  ∀ (P : ParabolicPair R) (hM : P.zeroLevi.IsInnerType),
    (P.zeroLevi.zeroReductive hM).HasCompactCartan → P.IsCuspidal

theorem zeroLeviCuspidality : ZeroLeviCuspidalityStatement (R := R) := by
  rintro P hM ⟨H, hH, hk⟩
  let e := P.zeroLeviCartanLieEquiv hM
  refine ⟨H.map e.toLieHom, isCartanSubalgebra_map_lieEquiv e H hH, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  exact R.mem_realKAlgebra.mpr ((P.zeroLevi.zeroReductive hM).mem_realKAlgebra.mp (hk hY))

/-- The discrete-series existence criterion gives cuspidality once a
zero Levi of inner type has an irreducible discrete series. -/
theorem isCuspidal_of_zeroLevi_discreteSeries (hM : P.zeroLevi.IsInnerType)
    (hExist : ∀ [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup],
      DiscreteSeriesExistenceStatement.{u, v, w} P.zeroLevi)
    {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
    (hσ : P.zeroLevi.IsIrreducibleDiscreteSeries σ) : P.IsCuspidal := by
  obtain ⟨hirr, _, m, b, μ, hμ, hds⟩ := hσ
  let _ : MeasurableSpace P.zeroLevi.zeroGroup := m
  let _ : BorelSpace P.zeroLevi.zeroGroup := b
  have ha (a : P.zeroLevi.splitComponent) : (a : P.zeroLeviSubgroup) = 1 :=
    P.zeroLevi.eq_one_of_mem_zeroGroup_of_mem_splitComponent hM
      (P.zeroLevi_zeroGroup_eq_top ▸ Subgroup.mem_top _) a.property
  apply zeroLeviCuspidality P hM
  apply (hExist hM μ hμ).1.mp
  refine ⟨σ, hirr, hds, 1, continuous_const, fun a x => ?_⟩
  simp [ha a]

end Langlands.RealReductive.ParabolicPair
