import Langlands.Covering.KazhdanPatterson.KPTraceRealPlaceSpin
import Langlands.Covering.KazhdanPatterson.KPTraceSpinInclusion
import Langlands.Covering.KazhdanPatterson.KPTraceSpinPowers
import Langlands.Covering.KazhdanPatterson.KPTraceCompactCoverPowers

/-! # Spin power families on arithmetic real double covers -/

noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure KTheory NumberField
open NormalizedTwoCocycle.Extension (projection inl)
open KPArchRadial WeilHilbertSymbol
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup

namespace RealSpinCover
variable {m : ℕ} {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Carry the projection, triangular coordinates and spin inclusion along an isomorphism. -/
def pullback (D : RealSpinCover m G) (e : H ≃ₜ* G) : RealSpinCover m H where
  proj := D.proj.comp e.toMonoidHom
  continuous_proj := D.continuous_proj.comp e.continuous
  lift := e.symm ∘ D.lift
  continuous_lift := e.symm.continuous.comp D.continuous_lift
  lift_one := by simp only [Function.comp_apply, D.lift_one, map_one]
  proj_lift := by
    intro x
    change D.proj (e (e.symm (D.lift x))) = _
    rw [e.apply_symm_apply, D.proj_lift]
  lift_mul := by
    intro x y
    simp only [Function.comp_apply, ← map_mul, D.lift_mul]
  covering := D.covering.comp_homeomorph e.toHomeomorph
  surjective := D.surjective.comp e.surjective
  central := by
    intro g hg
    have hc : e g ∈ Subgroup.center G := D.central (show e g ∈ D.proj.ker from hg)
    refine Subgroup.mem_center_iff.mpr fun x => e.injective ?_
    rw [map_mul, map_mul, Subgroup.mem_center_iff.mp hc]
  j := e.symm.toMonoidHom.comp D.j
  continuous_j := e.symm.continuous.comp D.continuous_j
  injective_j := e.symm.injective.comp D.injective_j
  proj_j := by
    intro s
    change (D.proj (e (e.symm (D.j s)))).val = _
    rw [e.apply_symm_apply, D.proj_j]
  kernel := by
    intro g hg
    obtain ⟨s,hs⟩ := D.kernel (show e g ∈ D.proj.ker from hg)
    refine ⟨s,?_⟩
    change e.symm (D.j s) = g
    rw [hs, e.symm_apply_apply]

theorem spinPower_compact [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NeZero m]
    (D : RealSpinCover m G) (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {a : ℝ} (ha : 0 < a) (R : ℝ) : HasCompactPowers ν (D.spinPower ν a R) :=
  ⟨(D.spinPower_radial ν a R 1).symmetry,_,D.spinPower_scaled ν ha R⟩
end RealSpinCover

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {hζ : (primitiveRoots 2 K).Nonempty}
  {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c) {w : InfinitePlace K} (hw : w.IsReal)
local notation "S" => (C.datum.localCocycle (.inr w))
local notation "B" => (NormalizedTwoCocycle.Extension (C.datum.localCocycle (.inr w)))

/-- The arithmetic spin cover in real matrix coordinates. -/
def realPlaceSpinCover : letI := C.topology (.inr w)
    RealSpinCover r B := by
  letI := C.topology (.inr w)
  exact (realSpinKPModel r c).pullback (C.realPlaceSpinIso hw)

private local instance : TopologicalSpace B := C.topology (.inr w)

theorem realPlaceSpinCover_proj (x : B) :
    (C.realPlaceSpinCover hw).proj x = realLinearModel hw r (projection S x) := by
  change (realSpinKPModel r c).proj (C.realPlaceSpinIso hw x) = _
  rw [realSpinKPModel_proj, C.realPlaceSpinIso_proj hw]

theorem realPlaceSpinCover_scalar (z : rootsOfUnity 2 K) :
    (C.realPlaceSpinCover hw).j (realCliffordSpinScalar r (realPlaceRootsEquiv hζ hw z)) =
      inl S z := by
  change (C.realPlaceSpinIso hw).symm ((realSpinKPModel r c).j _) = _
  rw [realSpinKPModel_scalar, ← C.realPlaceSpinIso_inl hw, ContinuousMulEquiv.symm_apply_apply]

/-- Both faithful sign characters are determined by their value at the nonidentity element. -/
theorem realPlaceSpinCover_sign (z : rootsOfUnity 2 K) :
    ((((realPlaceRootsEquiv hζ hw z) : ℝˣ) : ℝ) : ℂ) = (C.ε.val⁻¹ z : ℂ) := by
  by_cases hz : z = 1
  · simp [hz]
  have hz' : z ^ 2 = 1 := Subtype.ext z.property
  have h₁ : ((realPlaceRootsEquiv hζ hw z).val : ℝ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp (realPlaceRootsEquiv hζ hw z).property,
      Units.val_one]
  have h₂ : (C.ε.val⁻¹ z : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow,hz',map_one,Units.val_one]
  have hr := (sq_eq_one_iff.mp h₁).resolve_left fun h =>
    hz ((realPlaceRootsEquiv hζ hw).injective ((Subtype.ext (Units.ext h)).trans (map_one _).symm))
  have hc := (sq_eq_one_iff.mp h₂).resolve_left fun h =>
    hz ((inv_injective.comp C.ε.property) ((Units.ext h).trans (map_one C.ε.val⁻¹).symm))
  rw [hr,hc,Complex.ofReal_neg,Complex.ofReal_one]

theorem realPlaceSpinCover_genuine (F : B → ℂ)
    (hF : (C.realPlaceSpinCover hw).IsPositiveSpinRadial F) (z : rootsOfUnity 2 K) (g : B) :
    F (inl S z * g) = (C.ε.val⁻¹ z : ℂ) * F g := by
  rw [← C.realPlaceSpinCover_scalar hw z, hF.scalar, Complex.real_smul, C.realPlaceSpinCover_sign hw]

end KPTraceCoverData
end Langlands.KazhdanPatterson
