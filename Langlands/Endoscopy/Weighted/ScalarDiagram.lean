import Langlands.Endoscopy.Weighted.ScalarRealization
import Langlands.Endoscopy.Weighted.InducedCharacterProof
import Langlands.Endoscopy.Weighted.LocalModel

/-! # Simultaneous unramified comparison of the local families -/

noncomputable section
universe u v w

namespace Langlands.Endoscopy.Weighted.RootInduction.LocalData
open GroupScheme Nonstandard PrimeDescent

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
  (L : E.LocalData A π e) (b : RegularParameter π ρ S)

/-- A common multiple of the ordinary class periods in the entire diagram. -/
def diagramPeriod : ℕ :=
  let := Fintype.ofFinite E.Row
  L.U.scalarPeriod (E.image b) * ∏ i, (L.Ui i).scalarPeriod ((A i).restrict.map b)

theorem diagramPeriod_pos : 0 < L.diagramPeriod b := by
  let := Fintype.ofFinite E.Row
  exact Nat.mul_pos (L.U.scalarPeriod_pos _) (Finset.prod_pos fun i _ => (L.Ui i).scalarPeriod_pos _)

theorem ordinary_dvd_diagramPeriod : L.U.scalarPeriod (E.image b) ∣ L.diagramPeriod b :=
  dvd_mul_right _ _

theorem induced_dvd_diagramPeriod (i : E.Row) :
    (L.Ui i).scalarPeriod ((A i).restrict.map b) ∣ L.diagramPeriod b := by
  let := Fintype.ofFinite E.Row
  exact (Finset.dvd_prod_of_mem (fun j => (L.Ui j).scalarPeriod ((A j).restrict.map b))
    (Finset.mem_univ i)).trans (dvd_mul_left _ _)

variable (P : UnramifiedStage F)
  [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
  {π' : UnramifiedQuotient P.K Γ} (b' : RegularParameter π' ρ S)

/-- Simultaneous realizations on the ordinary and all induced rows at one parameter. -/
structure ScalarDiagram where
  ordinary : L.U.ScalarRealization (E.image b) P (E.image b')
  induced (i : E.Row) : (L.Ui i).ScalarRealization ((A i).restrict.map b) P ((A i).restrict.map b')

/-- The image and each restriction commute with the canonical lift of the parameter.
Thus the common period suffices even when the induced rows have different Weyl groups. -/
theorem scalarDiagram_nonempty (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ])
    (hd : Module.finrank F P.K ≡ 1 [MOD L.diagramPeriod b]) :
    Nonempty (L.ScalarDiagram b P (P.parameter hn b)) := by
  have ho := L.U.scalarRealization_nonempty (E.image b) P h hW hn
    (hd.of_dvd (L.ordinary_dvd_diagramPeriod b))
  rw [P.parameter_image hn E b] at ho
  have hrows (i : E.Row) : Nonempty ((L.Ui i).ScalarRealization ((A i).restrict.map b) P
      ((A i).restrict.map (P.parameter hn b))) := by
    rw [← P.parameter_restrict hn (A i).restrict b]
    exact (L.Ui i).scalarRealization_nonempty _ P (hi i)
      (isUnit_of_dvd_unit (Nat.cast_dvd_cast (E.weyl_dvd A i)) hW) hn
      (hd.of_dvd (L.induced_dvd_diagramPeriod b i))
  exact ⟨⟨ho.some, fun i => (hrows i).some⟩⟩

namespace ScalarDiagram
variable {L b P b'} (R : L.ScalarDiagram b P b')

/-- Equip the upper families with the induced endoscopic character. -/
def data : E.LocalData A π' e :=
  ofFamilies R.ordinary.family R.ordinary.normalized.levi (inducedCharacter E R.ordinary.family)
    (fun i => (R.induced i).family)

theorem normalized : R.data.U.Normalized := R.ordinary.normalized

theorem normalized_rows (i : E.Row) : (R.data.Ui i).Normalized := (R.induced i).normalized

/-- Character compatibility completes the input to unramified descent. -/
def toScalarLift (hc : ∀ c, L.character b c = R.data.character b'
    (R.ordinary.comparison.classes c)) : L.ScalarLift b P where
  quotient := π'
  data := R.data
  parameter := b'
  standard := R.normalized.standard
  standards i := (R.normalized_rows i).standard
  ordinary := R.ordinary.comparison
  induced i := (R.induced i).comparison
  character := hc

end ScalarDiagram
end Langlands.Endoscopy.Weighted.RootInduction.LocalData
