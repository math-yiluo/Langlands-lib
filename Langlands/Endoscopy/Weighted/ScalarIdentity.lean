import Langlands.Endoscopy.Weighted.LargeResidueDescent
import Langlands.Endoscopy.Weighted.ScalarChartValues

/-! # Descent from the equation at one lifted regular parameter -/

noncomputable section
universe u v w
namespace Langlands.Endoscopy.Weighted.RootInduction.LocalData
open Nonstandard PrimeDescent LocalField
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
  {L : E.LocalData A π e} {b : RegularParameter π ρ S} {P : UnramifiedStage F}

section Comparison
variable [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
  {hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]}
  (R : L.ScalarDiagram b P (P.parameter hn b))

/-- The endoscopic weights agree in any such diagram in degrees one modulo the
ordinary scalar period. -/
theorem ScalarDiagram.character_eq
    (hm : Module.finrank F P.K ≡ 1 [MOD L.U.scalarPeriod (E.image b)]) (c) :
    L.character b c = R.data.character (P.parameter hn b) (R.ordinary.comparison.classes c) := by
  obtain ⟨X, hx, _⟩ := b.property.1
  have hy := P.parameter_rep hn hx
  obtain ⟨⟨B⟩, hw⟩ := L.isCharacter b X hx
  obtain ⟨⟨B'⟩, hw'⟩ := R.data.isCharacter (P.parameter hn b) (P.values.comp X) hy
  have hc : Continuous (algebraMap F P.K) :=
    ClassFieldTheory.Local.spectralFiniteExtension_algebraMap_continuous F P.K
  exact R.ordinary.comparison.alignment.scalar_evaluation P.closureEquiv B B'
    R.ordinary.sep (fun _ => rfl) hc hm R.ordinary.pinned (hw B) (hw' B') c
    (R.ordinary.comparison.classes c) (R.ordinary.comparison.conjugate c)

/-- Assemble a scalar lift with its character comparison at the diagram period. -/
def ScalarDiagram.liftOfPeriod (hd : Module.finrank F P.K ≡ 1 [MOD L.diagramPeriod b]) :
    L.ScalarLift b P :=
  R.toScalarLift (R.character_eq (hd.of_dvd (L.ordinary_dvd_diagramPeriod b)))

end Comparison

/-- The bound on the residue field and the additional congruence modulus may both
depend on the parameter. Only one realization of its lift is needed at each large stage. -/
theorem equation_of_large_stages (L : E.LocalData A π e) (b : RegularParameter π ρ S)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hU : L.U.Normalized) (hUi : ∀ i, (L.Ui i).Normalized)
    (N m : ℕ) (hm : 0 < m)
    (large : ∀ (P : UnramifiedStage F) [CharP P.K p]
        [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
        (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]),
      Module.finrank F P.K ≡ 1 [MOD L.diagramPeriod b] →
      Module.finrank F P.K ≡ 1 [MOD m] → N < residueCardinality P.K →
      InfinityCartan D (ResidueField P.K) →
      ∃ R : L.ScalarDiagram b P (P.parameter hn b), R.data.Equation (P.parameter hn b)) :
    L.Equation b := by
  have hu : IsUnit (Nat.card D.datum.weylGroup : F) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff F p]
  have hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) := by
    simpa only [map_natCast] using hu.map (algebraMap F (SeparableClosure F))
  refine L.equation_of_scalar_lifts b hU.standard (fun i => (hUi i).standard)
    (Nat.mul_pos (Nat.mul_pos (Nat.card_pos (α := Γ)) (L.diagramPeriod_pos b)) hm)
    (max N (Nat.card D.I)) ?_
  intro P hd
  let : Algebra F (SeparableClosure P.K) := Algebra.compHom _ (algebraMap F P.K)
  let : IsScalarTower F P.K (SeparableClosure P.K) := IsScalarTower.of_algebraMap_eq' rfl
  have h := hd.of_dvd (dvd_mul_right _ _)
  have hn := h.of_dvd (dvd_mul_right _ _)
  have hr := h.of_dvd (dvd_mul_left _ _)
  by_cases hq : max N (Nat.card D.I) < residueCardinality P.K
  · have : CharP P.K p := charP_of_injective_algebraMap (algebraMap F P.K).injective p
    obtain ⟨hN, hD⟩ := max_lt_iff.mp hq
    obtain ⟨R, hR⟩ := large P hn hr (hd.of_dvd (dvd_mul_left _ _)) hN (P.infinityCartan p hw hD)
    exact ⟨R.liftOfPeriod hr, fun _ => hR⟩
  · obtain ⟨R⟩ := L.scalarDiagram_nonempty b P hU hUi hW hn hr
    exact ⟨R.liftOfPeriod hr, fun h' => (hq h').elim⟩

/-- A uniform large-residue identity implies the full identity at the given field. -/
theorem standard_of_large (L : E.LocalData A π e) (p : ℕ) [Fact p.Prime] [CharP F p]
    (N : ℕ)
    (large : ∀ (P : UnramifiedStage F) [CharP P.K p], N < residueCardinality P.K →
      InfinityCartan D (ResidueField P.K) → ∀ {π' : UnramifiedQuotient P.K Γ}
        (L' : E.LocalData A π' e), StandardLocalIdentity L' p) :
    StandardLocalIdentity L p :=
  L.standard_of_large_residue p N large fun _ _ _ _ _ _ _ hm R => R.character_eq hm

end Langlands.Endoscopy.Weighted.RootInduction.LocalData
