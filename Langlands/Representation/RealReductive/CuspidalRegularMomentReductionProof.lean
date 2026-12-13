import Langlands.Representation.RealReductive.CuspidalRegularMomentReductionStatement
import Langlands.Representation.RealReductive.CompactCartanShiftedFourier
import Langlands.Representation.RealReductive.CuspidalWeylFormula
import Langlands.Representation.RealReductive.CuspidalMomentIntegral

set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup MeasureTheory
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v

/-- The compact Cartan identity limit detects a regular character moment. -/
theorem cuspidalRegularMomentReduction
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CuspidalRegularMomentReductionStatement R := by
  intro hlim hI h f hf hne
  obtain ⟨hv,hl⟩ := hlim hI h
  constructor
  · by_contra hn
    exact hne (congrFun (hv hn f hf) 1)
  intro hG 𝔱 ht _ _ μ hμ _ _ τ hτ hp
  obtain ⟨Δ,L,c,hΔ,_,hL,hc,hl'⟩ := hl hG 𝔱 ht μ hμ
  obtain ⟨φ,F,hφ,hF,heq,ho,hd⟩ := hl' f hf
  have hm : ShiftedTorusFourier.mixed (R.corootVector 𝔱) L F 0 ≠ 0 := by
    unfold ShiftedTorusFourier.mixed
    rw [hd]
    exact mul_ne_zero hc hne
  obtain ⟨lam,χ,hr,hχ,hχ',hi⟩ := exists_regular_shifted_fourier ht τ hΔ hL hφ hF heq hm
  obtain ⟨hlam,Θ,b,hΘ,hb,hweyl⟩ := CuspidalWeyl.formula h ht hΔ hr hχ hχ' μ f φ ho
  exact ⟨lam,Θ,hlam,hr,hΘ,R.cartanMoment_ne_of_weyl_sum h 𝔱 ht μ τ f Θ
    (fun t => φ t * (χ t : ℂ)) (hφ.mul (Units.continuous_val.comp hχ)) hi b hb hweyl⟩

end Langlands.RealReductive
