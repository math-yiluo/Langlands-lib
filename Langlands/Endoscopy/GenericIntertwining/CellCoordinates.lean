import Langlands.Endoscopy.GenericIntertwining.FullRadical

/-! # The Weyl quotient and both normalized actions from a single Jacquet cell -/

noncomputable section
open MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining

open HarmonicAnalysis
variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [MeasurableSpace H] {U : Subgroup H} {χ : U →* ℂˣ}
    {D P : Parabolic H} {w : Lift D P} {c : JacquetCell U}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ D.M V}
    {ω : Module.Dual ℂ V} {s : ℂ}

namespace JacquetCell

/-- Project the cell in the target radical to the Weyl integration domain. -/
def projectWeyl (c : JacquetCell U) (w : Lift D P) (h : c.domain ≤ P.N) (x : c.domain) :
    w.domain := Quotient.mk _ (Subgroup.inclusion h x)

/-- A common full cell with the inverse long representative and the
measure obtained by projection to the Weyl quotient. -/
structure Full (c : JacquetCell U) (w : Lift D P) [MeasurableSpace w.domain]
    (ξ : Measure w.domain) : Prop where
  source : c.domain = D.N
  target : c.domain = P.N
  lift : c.long⁻¹ = w.rep
  projected : c.μ.map (c.projectWeyl w target.le) = ξ

namespace Full
variable [MeasurableSpace w.domain] {ξ : Measure w.domain} (h : c.Full w ξ)
    {R : Type*} [Group R] {B : Type*} [MeasurableSpace B]
    {ι : R →* H} {n : B → R} {ν : Measure B} {r : B → c.domain}

include h in
omit [LocallyCompactSpace H] [NonarchimedeanGroup H] [MeasurableSpace B] in
theorem source_mem (he : ∀ b, (r b : H) = ι (n b)) (b : B) : ι (n b) ∈ D.N := by
  rw [← he, ← h.source]
  exact (r b).2

omit [LocallyCompactSpace H] [NonarchimedeanGroup H] [MeasurableSpace H]
  [MeasurableSpace w.domain] in
/-- If the Weyl lift sends the indicated diagonal to the source
diagonal under inverse conjugation, its target membership follows. -/
theorem target_mem {v : R} (hl : ι v = w.rep) {x y : R}
    (he : v⁻¹ * x = y * v⁻¹) (hy : ι y ∈ D.M) : ι x ∈ P.M := by
  have hw : w.rep⁻¹ * ι x = ι y * w.rep⁻¹ := by
    rw [← hl, ← map_inv, ← map_mul, he, map_mul]
  have hx := (w.carries (ι y)).mp hy
  rw [mul_assoc, ← hw, mul_inv_cancel_left] at hx
  exact hx

def chart [BorelSpace H] [BorelSpace w.domain] (h : c.Full w ξ) (v : R) (hl : ι v = w.rep)
    (hr : MeasurePreserving r ν c.μ) (he : ∀ b, (r b : H) = ι (n b)) :
    RankOneChart D.N P.N w.rep ξ v n ν := by
  have ht (b : B) : ι (n b) ∈ P.N := by
    rw [← he, ← h.target]
    exact (r b).2
  refine ⟨ι, hl, ht, ?_⟩
  have hp : MeasurePreserving (c.projectWeyl w h.target.le) c.μ ξ :=
    ⟨(continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)).measurable, h.projected⟩
  have heq : (fun b => (Quotient.mk _ (⟨ι (n b), ht b⟩ : P.N) : w.domain)) =
      c.projectWeyl w h.target.le ∘ r := by
    funext b
    exact congrArg (fun x : P.N => (Quotient.mk _ x : w.domain)) (Subtype.ext (he b).symm)
  rw [heq]
  exact hp.comp hr

end Full
end JacquetCell

variable [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace w.domain]
    [BorelSpace w.domain] {ξ : Measure w.domain}
    {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

section Split
open GroupScheme.SplitExistence SL2

/-- Obtain the split Weyl chart and both normalized weights from the
Jacquet chart and the diagonal action on the inducing functional. -/
theorem SplitCell.coordinates {ι : G F →* H} {ψ : UnitaryAdditiveCharacter F}
    {dx : AdditiveHaarMeasure F} {η : Quasicharacter F} (r : SplitCell c χ ι ψ dx)
    (h : c.Full w ξ) (hm : ∀ a, ι (sl2Diag a) ∈ D.M)
    (he : ∀ a v, ω (π ⟨_, hm a⟩ v) = (η a : ℂ) * TateRecovery.absPower a s * ω v) :
    ∃ a : RankOneChart D.N P.N w.rep ξ (shahidiWeyl F) sl2Upper dx.measure,
      a.ι = ι ∧ SplitWeight D π ω a.ι η s ∧ SplitWeight P (w.act π) ω a.ι η⁻¹ (-s) := by
  have hl : ι (shahidiWeyl F) = w.rep := by rw [shahidiWeyl, map_inv, ← r.long, h.lift]
  have ht (a : Fˣ) : ι (sl2Diag a) ∈ P.M :=
    JacquetCell.Full.target_mem hl (by rw [shahidiWeyl, inv_inv, weyl_action]) (hm a⁻¹)
  let a := h.chart (shahidiWeyl F) hl r.measure r.coordinate
  exact ⟨a, rfl, RootTorus.split_pair a (r.torus h.source hm) (r.torus h.target ht)
    (h.source_mem r.coordinate) he⟩

end Split

section Unitary
open SU21 GroupScheme.SU3Root
variable {E : Type*} [Field E] [CharZero E] [CharZero F] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsModuleTopology F E] [MeasurableSpace E] [BorelSpace E]

/-- The unitary chart has the prescribed product measure. The diagonal
input only concerns the source, including its norm-one character. -/
theorem UnitaryCell.coordinates {ι : group F E →* H} {ψ : UnitaryAdditiveCharacter E}
    {dx : AdditiveHaarMeasure E} {dy : AdditiveHaarMeasure (TraceZero F E)}
    [SFinite dx.measure] [SFinite dy.measure]
    {η : Quasicharacter E} {δ : ContinuousMonoidHom (normOne F E) ℂˣ}
    (r : UnitaryCell c χ ι ψ dx dy) (h : c.Full w ξ) (hm : ∀ a, ι (m F E a) ∈ D.M)
    (he : ∀ a v, ω (π ⟨_, hm a⟩ v) =
      (η a : ℂ) * (δ ((ratio F a)⁻¹) : ℂ) * TateRecovery.absPower a s * ω v) :
    ∃ a : RankOneChart D.N P.N w.rep ξ (SU21.w F E)
        (fun b : E × TraceZero F E => n b.1 b.2) (dx.measure.prod dy.measure),
      a.ι = ι ∧ UnitaryWeight D π ω a.ι η δ s ∧
        UnitaryWeight P (w.act π) ω a.ι (reflected F η) δ (-s) := by
  have hl : ι (SU21.w F E) = w.rep := by
    have hw := h.lift
    rw [r.long, ← map_inv, w_inv] at hw
    exact hw
  have ht (a : Eˣ) : ι (m F E a) ∈ P.M :=
    JacquetCell.Full.target_mem hl (w_mul_m a) (hm _)
  let a := h.chart (n := fun b : E × TraceZero F E => n b.1 b.2)
    (SU21.w F E) hl r.measure r.coordinate
  exact ⟨a, rfl, RootTorus.unitary_pair a (r.torus h.source hm) (r.torus h.target ht)
    (fun b d => h.source_mem (n := fun x : E × TraceZero F E => n x.1 x.2)
      r.coordinate (b,d)) he⟩

end Unitary
end Langlands.Endoscopy.GenericIntertwining
