import Langlands.Shimura.Unitary.HarrisClozelIsometryIntegrality
import Langlands.Shimura.Unitary.HarrisClozelDivisionChartLevels
import Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance high] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

open NumberField Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct

namespace Langlands.Shimura.HarrisClozel
open KottwitzUnramified CentralSimpleUnitaryData

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} {q : Global.FinitePlace ℚ}
  (c d : UnramifiedChart D.toSecondKindInvolution q n)

/-- The two charts pull back the full integral matrix order to the same
order in each completion. -/
def SameChartOrders : Prop :=
  ∀ (w : FinitePlacesAbove F q) (x : w.1.adicCompletion F ⊗[F] A),
    c.charts w x ∈ (w.1.adicCompletionIntegers F).toSubring.matrix ↔
    d.charts w x ∈ (w.1.adicCompletionIntegers F).toSubring.matrix

private theorem chartEquiv_transition (w : FinitePlacesAbove F q) (x : q.adicCompletion ℚ ⊗[ℚ] A) :
    d.charts w ((c.charts w).symm (chartEquiv c.charts x w)) = chartEquiv d.charts x w := by
  change d.charts w ((c.charts w).symm (c.charts w ((PlaceTensor.placeTensorEquiv (K := F) q A) x w))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

section Points
variable [IsScalarTower E F A]

private theorem rational_isometry_point (g : (Matrix (Fin n) (Fin n) ℚ)ˣ)
    (hg : IsAntiDiagonalIsometry g) :
    ∃ x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q),
      pointUnit c.charts (D.unitaryLocalInclusion q x) =
        Units.map (rationalMatrixFamily F q n).toMonoidHom g := by
  let u := Units.map (rationalMatrixFamily F q n).toMonoidHom g
  have hi : transportedInvolution D.toSecondKindInvolution c.charts u.val = u.inv := by
    funext w
    apply Matrix.ext
    intro i j
    rw [c.involution_eq]
    change c.conj w (rationalMatrixFamily F q n g.val (placeConj (E := E) q w) j.rev i.rev) =
      rationalMatrixFamily F q n (g⁻¹).val w i j
    rw [rationalMatrixFamily_apply, rationalMatrixFamily_apply, hg i j, eq_ratCast, eq_ratCast,
      map_ratCast]
  have he : u.val * transportedInvolution D.toSecondKindInvolution c.charts u.val =
      chartEquiv c.charts (algebraMap (q.adicCompletion ℚ) (q.adicCompletion ℚ ⊗[ℚ] A)
        ((1 : (q.adicCompletion ℚ)ˣ) : q.adicCompletion ℚ)) := by
    rw [hi, u.val_inv, Units.val_one, map_one, map_one]
  let y := mkPoint (σ := D.toSecondKindInvolution) c.charts u 1 he
  refine ⟨D.unitaryLocalLift q y (by rfl), ?_⟩
  rw [unitaryLocalInclusion_lift]
  exact pointUnit_mkPoint c.charts u 1 he

theorem preservesIntegralIsometries_of_unitaryLevel_le (h : unitaryLevel c ≤ unitaryLevel d)
    (w : FinitePlacesAbove F q) :
    PreservesIntegralIsometries F q n w ((c.charts w).symm.trans (d.charts w)) := by
  intro g hg h₁ h₂
  obtain ⟨x, hx⟩ := rational_isometry_point c g hg
  have hc : x ∈ unitaryLevel c := by
    rw [mem_unitaryLevel, c.mem_level, hx]
    exact ⟨h₁, h₂⟩
  have hd := h hc
  rw [mem_unitaryLevel, d.mem_level] at hd
  change d.charts w ((c.charts w).symm ((Units.map (rationalMatrixFamily F q n).toMonoidHom g).val w)) ∈ _
  rw [← hx, pointUnit_val, chartEquiv_transition c d]
  exact hd.1 w

variable (D) in
theorem eventually_sameChartOrders :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ c d : UnramifiedChart D.toSecondKindInvolution q n,
      unitaryLevel c = unitaryLevel d → SameChartOrders c d := by
  filter_upwards [eventually_integral_of_isometries F n] with q hq c d h w x
  constructor
  · intro hx
    simpa only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] using
      hq w _ (preservesIntegralIsometries_of_unitaryLevel_le c d h.le w) _ hx
  · intro hx
    simpa only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] using
      hq w _ (preservesIntegralIsometries_of_unitaryLevel_le d c h.ge w) _ hx

end Points

theorem SameChartOrders.divisionOrder (h : SameChartOrders c d) :
    divisionChartOrder D c = divisionChartOrder D d := by
  ext x
  change chartEquiv c.charts x ∈ integralMatrices F q n ↔ chartEquiv d.charts x ∈ integralMatrices F q n
  exact forall_congr' fun w => h w ((PlaceTensor.placeTensorEquiv (K := F) q A) x w)

theorem SameChartOrders.divisionLevel (h : SameChartOrders c d) :
    divisionRationalChartLevel D c = divisionRationalChartLevel D d := by
  unfold divisionRationalChartLevel
  rw [SameChartOrders.divisionOrder c d h]

open Langlands.GroupScheme FiniteAlgebraUnits FiniteAlgebraUnits.PlaceChart

theorem SameChartOrders.splitLevel [FiniteDimensional F A] {r : ℕ}
    {D' : CentralSimpleUnitaryData E F A (r + 1)}
    {s t : UnramifiedChart D'.toSecondKindInvolution q (r + 1)}
    (h : SameChartOrders s t) (w : FinitePlacesAbove F q) :
    integralOpenSubgroup A w.1 r (s.charts w) = integralOpenSubgroup A w.1 r (t.charts w) := by
  refine SetLike.ext fun g => ?_
  let u := affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inr w.1)) g
  exact and_congr (h w u.val) (h w u.inv)

end Langlands.Shimura.HarrisClozel
