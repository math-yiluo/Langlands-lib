import Langlands.Stabilization.Descent.PGL2Product

/-! # Scalar Haar cancellation on the neutral orbital quotient -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Matrix MeasureTheory QuotientIntegration
open scoped ENNReal

namespace PGL2Involution

variable (k : Type) [NontriviallyNormedField k]

/-- The topology of the quotient by the full scalar subgroup. -/
abbrev projectiveTopology : TopologicalSpace (PGL2 k) :=
  inferInstanceAs (TopologicalSpace (GL2 k ⧸ Subgroup.center (GL2 k)))

/-- Integrate over the scalar fibres with the indicated Haar measure. -/
def ScalarFormula {G H : Type} [MeasurableSpace G] [MeasurableSpace H]
    (dc : @Measure kˣ (borel kˣ)) (dg : Measure G) (dh : Measure H)
    (act : kˣ → G → G) (π : G → H) : Prop :=
  letI := borel kˣ
  ∀ f : G → ℝ≥0∞, Measurable f → ∃ F : H → ℝ≥0∞, Measurable F ∧
    (∀ g, F (π g) = ∫⁻ c, f (act c g) ∂dc) ∧ (∫⁻ y, F y ∂dh) = ∫⁻ g, f g ∂dg

/-- The same neutral quotient measure, before and after the scalar quotient. -/
def NeutralHaar : Prop :=
  letI := projectiveTopology k
  letI := borel (GL2 k)
  letI := borel (upstairs k)
  letI := borel (Q k)
  letI := borel (PGL2 k)
  letI := borel (torus k)
  letI := borel (LeftQuotient (torus k))
  letI : BorelSpace (GL2 k) := ⟨rfl⟩
  letI : BorelSpace (upstairs k) := ⟨rfl⟩
  letI : BorelSpace (Q k) := ⟨rfl⟩
  letI : BorelSpace (PGL2 k) := ⟨rfl⟩
  letI : BorelSpace (torus k) := ⟨rfl⟩
  letI : BorelSpace (LeftQuotient (torus k)) := ⟨rfl⟩
  ∃ _ : IsTopologicalGroup (PGL2 k),
  ∃ e : Q k ≃ₜ LeftQuotient (torus k),
    (∀ g : GL2 k, e (Quotient.mk _ g) = Quotient.mk _ (ProjGenLinGroup.mk g)) ∧
    ∀ (m : Measures k) (dg : Measure (GL2 k)) (dt : Measure (upstairs k))
      [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [dt.IsHaarMeasure] [dt.IsMulRightInvariant],
      IsCompatible (upstairs k) dg dt m.ν →
      ∃ (act : kˣ → upstairs k → upstairs k) (dG : Measure (PGL2 k)) (dT : Measure (torus k)),
        (∀ c g, (act c g).val = GeneralLinearGroup.scalar (Fin 2) c * g.val) ∧
        dG.IsHaarMeasure ∧ dG.IsMulRightInvariant ∧ dT.IsHaarMeasure ∧
        ScalarFormula k m.dc dg dG (fun c g => GeneralLinearGroup.scalar (Fin 2) c * g)
          ProjGenLinGroup.mk ∧
        ScalarFormula k m.dc dt dT act (fun g => ⟨ProjGenLinGroup.mk g.val, g, g.property, rfl⟩) ∧
        ∃ _ : dT.IsMulRightInvariant, IsCompatible (torus k) dG dT (m.ν.map e)

end PGL2Involution

open PGL2Involution

/-- Local cancellation for every place used by the rational test. -/
def PGL2HaarStatement : Prop :=
  NeutralHaar ℝ ∧ ∀ p : Primes, NeutralHaar (FieldAt p)

end Langlands.Stabilization.Descent
