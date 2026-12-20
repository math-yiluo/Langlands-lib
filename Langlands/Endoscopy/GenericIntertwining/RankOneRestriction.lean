import Langlands.Endoscopy.GenericIntertwining.GradedWord
import Langlands.Endoscopy.GenericIntertwining.MonomialUnitary

/-! # Restricting weak Weyl integrals to a rank-one group -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory

universe u v m r b g

variable {H : Type g} [Group H] {M : Type m} [Group M] [TopologicalSpace M]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ M V}
    {R : Type r} [Group R] {B : Type b} [MeasurableSpace B]

/-- A parametrization of the ambient Weyl quotient by the root coordinates of
`R`. Only the map to the quotient needs to preserve measure. -/
structure RankOneChart (N N' : Subgroup H) (w : H) [MeasurableSpace (WeylQuotient N N' w)]
    (μ : Measure (WeylQuotient N N' w)) (v : R) (n : B → R) (ν : Measure B) where
  ι : R →* H
  lift : ι v = w
  root : ∀ t, ι (n t) ∈ N'
  measure : MeasurePreserving (fun t => (Quotient.mk _ (⟨ι (n t), root t⟩ : N') :
    WeylQuotient N N' w)) ν μ

namespace RankOneChart

variable {N N' : Subgroup H} {w : H} [MeasurableSpace (WeylQuotient N N' w)]
    {μ : Measure (WeylQuotient N N' w)} {v : R} {n : B → R} {ν : Measure B}
    (c : RankOneChart N N' w μ v n ν) (ℓ : SmoothDual ρ)

/-- Pull back and then read a scalar coordinate of the inducing space. -/
def read (f : H → V) (g : R) : ℂ := ℓ.val (f (c.ι g))

/-- Scalar absolute convergence and the integral formula at every point of
restriction, with the representative of the chosen pinning. -/
theorem weyl {f j : H → V} (hj : ∀ x, HasWeylIntegral ρ N N' w μ f x (j x)) (g : R) :
    Integrable (fun t => c.read ℓ f (v⁻¹ * n t * g)) ν ∧
    (∫ t, c.read ℓ f (v⁻¹ * n t * g) ∂ν) = c.read ℓ j g := by
  obtain ⟨F, hF, h⟩ := hj (c.ι g)
  let q := fun t => (Quotient.mk _ (⟨c.ι (n t), c.root t⟩ : N') : WeylQuotient N N' w)
  have hq : MeasurePreserving q ν μ := c.measure
  have he : (fun t => c.read ℓ f (v⁻¹ * n t * g)) = fun t => ℓ.val (F (q t)) := by
    funext t
    simp only [q, hF, read, map_mul, map_inv, c.lift]
  rw [he]
  refine ⟨hq.integrable_comp_of_integrable (h ℓ).1, ?_⟩
  have hm := (h ℓ).1.aestronglyMeasurable
  rw [← hq.map_eq] at hm
  rw [← integral_map hq.measurable.aemeasurable hm, hq.map_eq]
  exact (h ℓ).2

/-- The long cell for the Jacquet integral may use a different representative
from the intertwiner. -/
theorem jacquet {Y : Subgroup H} [MeasurableSpace Y] {ξ : Measure Y}
    (p : B → Y) (hp : MeasurePreserving p ν ξ) (hn : ∀ t, (p t : H) = c.ι (n t))
    (χ : Y → ℂ) (a : R) (f : H → V)
    (hf : Integrable (fun y : Y => ℓ.val (f ((c.ι a)⁻¹ * y)) * χ y) ξ) :
    Integrable (fun t => c.read ℓ f (a⁻¹ * n t) * χ (p t)) ν ∧
    (∫ t, c.read ℓ f (a⁻¹ * n t) * χ (p t) ∂ν) =
      ∫ y : Y, ℓ.val (f ((c.ι a)⁻¹ * y)) * χ y ∂ξ := by
  have he : (fun t => c.read ℓ f (a⁻¹ * n t) * χ (p t)) =
      fun t => ℓ.val (f ((c.ι a)⁻¹ * (p t : H))) * χ (p t) := by
    simp only [read, map_mul, map_inv, hn]
  rw [he]
  refine ⟨hp.integrable_comp_of_integrable hf, ?_⟩
  have hm := hf.aestronglyMeasurable
  rw [← hp.map_eq] at hm
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]

/-- A difference used for regularization restricts to the same difference. -/
theorem difference (f : H → V) (u : R) :
    c.read ℓ (fun x => f (x * c.ι u) - f x) = fun g => c.read ℓ f (g * u) - c.read ℓ f g := by
  funext g
  simp only [read, map_sub, map_mul]

/-- Absolute convergence and the scalar value in root coordinates. -/
def JacquetValue (a : R) (ψ : B → ℂ) (f : H → V) (z : ℂ) : Prop :=
  Integrable (fun t => c.read ℓ f (a⁻¹ * n t) * ψ t) ν ∧
    (∫ t, c.read ℓ f (a⁻¹ * n t) * ψ t ∂ν) = z

end RankOneChart

namespace InversionField

open GroupScheme.SplitExistence
open MeasureTheory HarmonicAnalysis Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.NonabelianSystem

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (A : Extension K)
    (e : ReciprocityFamily K) (ε : Assignment.{u,u} K) (hε : IsSystem K e ε)
    (ψ : AdditiveCharacter K A) (μ : SelfDualMeasure K A ψ)
    (ν : ∀ k : InversionField K A, SelfDualMeasure K k.val
      (traceCharacter K A k.val k.property ψ))
    (F : InversionField K A) (a : ShahidiStep (InversionField K A)) (t : ℂ)
    {N N' : Subgroup H} {w : H} [MeasurableSpace (WeylQuotient N N' w)]
    {ξ : Measure (WeylQuotient N N' w)} (ℓ : SmoothDual ρ)
    (f j : H → V) (hj : ∀ x, HasWeylIntegral ρ N N' w ξ f x (j x))
    (z z' : ℂ)

open SL2 in
/-- Root, inducing and integral data in the split chart. -/
def SplitChart : Prop :=
    letI := (fieldData K F.val).topology
    letI := (fieldData K F.val).valuativeRel
    letI := (fieldData K F.val).localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.val.field
    letI := borel F.val.field
    letI : BorelSpace F.val.field := ⟨rfl⟩
    a.line.roots = [.sl F] ∧
    ∃ χ : FieldCharacter K F.val, (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
      let φ := traceCharacter K A F.val F.property ψ
      let dx := (ν F).val
      let s : ℂ := a.multiple.val * t
      let u := (exists_shift φ).choose
      a.grades = [monomial K A e ε (oppositeCharacter K A ψ) (oppositeMeasure K A ψ μ)
        F χ 1 one_pos] ∧ 0 < s.re ∧ s.re < 1 ∧
      ∃ c : RankOneChart N N' w ξ (shahidiWeyl F.val.field) sl2Upper dx.measure,
        IsSection χ s (c.read ℓ f) ∧
        c.JacquetValue ℓ sl2Weyl (fun b => φ.complex (-b)) f z ∧
        c.JacquetValue ℓ sl2Weyl (fun b => φ.complex (-b))
          (fun x => j (x * c.ι (sl2Upper u)) - j x) ((φ.complex u - 1) * z')

include hj in
open SL2 in
/-- Restriction of one inner Weyl integral to a split rank-one group.
The target is evaluated on a convergent unipotent difference. -/
theorem split_restriction (h : SplitChart (N := N) (N' := N') (w := w) (ξ := ξ)
    K A e ε ψ μ ν F a t ℓ f j z z') :
    a.coefficient (conjugate K A e ε hε ψ μ ν) t * z' = z := by
  let := (fieldData K F.val).topology
  let := (fieldData K F.val).valuativeRel
  let := (fieldData K F.val).localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  let := borel F.val.field
  have : BorelSpace F.val.field := ⟨rfl⟩
  obtain ⟨hr, χ, hχ, hgrades, hs, hs', c, hf, hz, hz'⟩ := h
  let φ := traceCharacter K A F.val F.property ψ
  let dx := (ν F).val
  let s : ℂ := a.multiple.val * t
  let u := (exists_shift φ).choose
  have hi : c.read ℓ j = shahidiJ dx (c.read ℓ f) := by
    funext g
    exact (c.weyl ℓ hj g).2.symm
  have hw : stableOmega φ dx (c.read ℓ j) = z' := by
    have he := hz'.2
    rw [c.difference] at he
    have he' : omega φ dx (SL2.difference u (c.read ℓ j)) = -((φ.complex u - 1) * z') := by
      rw [← he, ← integral_neg]
      unfold omega
      apply integral_congr_ae
      filter_upwards with b
      simp only [SL2.difference, chart, ← neg_mul, neg_sub]
      rfl
    change omega φ dx (SL2.difference u (c.read ℓ j)) / (1 - φ.complex u) = z'
    rw [he', ← neg_mul, neg_sub, mul_div_cancel_left₀]
    exact sub_ne_zero.mpr (exists_shift φ).choose_spec.symm
  have h := (((split_coefficient K A e ε hε ψ μ ν F a.line hr χ hχ).1 s hs hs').2 _).mpr
    rfl _ hf
  rw [← hi, hw] at h
  rw [ShahidiStep.coefficient, hgrades, ← hz.2]
  exact h

private theorem extensionCharZero (T : PadicField.{u} p) : CharZero T.Carrier :=
  Algebra.charZero_of_charZero (Padic p) T.Carrier

open private SU21.line_topology' from Langlands.Endoscopy.SU21.JacquetProof

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.secondCountableTopology

open SU21 in
include hj in
private theorem restricted_unitary {P Q : Type u} [Field P] [Field Q] [Algebra P Q]
    [CharZero P] [CharZero Q] [Algebra.IsQuadraticExtension P Q]
    [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (dz : AdditiveHaarMeasure Q) (dy : AdditiveHaarMeasure (TraceZero P Q))
    [SFinite dz.measure] [SFinite dy.measure]
    (ψE : UnitaryAdditiveCharacter Q) (u : Q) (hu : ψE.complex u ≠ 1)
    (c : RankOneChart N N' w ξ (SU21.w P Q) (fun b : Q × TraceZero P Q => n b.1 b.2)
      (dz.measure.prod dy.measure))
    (hz : c.JacquetValue ℓ (SU21.w P Q) (fun b => ψE.complex (-b.1)) f z)
    (hz' : c.JacquetValue ℓ (SU21.w P Q) (fun b => ψE.complex (-b.1))
      (fun x => j (x * c.ι (n u 0)) - j x) ((ψE.complex u - 1) * z'))
    (C : ℂ) (hc : LocalCoefficientAt C (whittaker ψE dz dy (c.read ℓ f))
      (regularWhittaker ψE dz dy u (intertwine dz dy (c.read ℓ f)))) : C * z' = z := by
  have hi : c.read ℓ j = intertwine dz dy (c.read ℓ f) := by
    funext g
    obtain ⟨hint, hval⟩ := c.weyl ℓ hj g
    exact hval.symm.trans (integral_prod _ hint)
  have hw : regularWhittaker ψE dz dy u (c.read ℓ j) = z' := by
    have he := (integral_prod _ hz'.1).symm.trans hz'.2
    rw [c.difference] at he
    unfold regularWhittaker whittaker cell rightN
    simp only [mul_one, Pi.sub_apply]
    rw [he, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu)]
  have ho : whittaker ψE dz dy (c.read ℓ f) = z := by
    unfold whittaker cell
    simp only [mul_one]
    exact (integral_prod _ hz.1).symm.trans hz.2
  rw [← hi, hw, ho] at hc
  exact hc

variable (E : InversionField K A) (h : F.val.field ≤ E.val.field)

set_option maxHeartbeats 1600000 in
open SU21 in
/-- The multipliable root, with central integration first. -/
def UnitaryChart : Prop :=
    letI : Algebra (Padic p) F.val.field := (F.val.asPadicField (p := p)).algebra
    letI : Algebra (Padic p) E.val.field := (E.val.asPadicField (p := p)).algebra
    letI : Algebra F.val.field E.val.field := (IntermediateField.inclusion h).toAlgebra
    letI : IsScalarTower (Padic p) F.val.field E.val.field := IsScalarTower.of_algebraMap_eq' rfl
    letI := (fieldData K F.val).topology
    letI := (fieldData K F.val).valuativeRel
    letI := (fieldData K F.val).localField
    letI := (fieldData K E.val).topology
    letI := (fieldData K E.val).valuativeRel
    letI := (fieldData K E.val).localField
    letI : CharZero F.val.field := extensionCharZero (F.val.asPadicField (p := p))
    letI : CharZero E.val.field := extensionCharZero (E.val.asPadicField (p := p))
    letI : IsModuleTopology F.val.field E.val.field :=
      PadicField.padicTowerModuleTopology p (F.val.asPadicField (p := p)) (E.val.asPadicField (p := p))
    letI := LocalFieldTopology.totallyDisconnectedSpace F.val.field
    letI := LocalFieldTopology.totallyDisconnectedSpace E.val.field
    letI := borel F.val.field
    letI := borel E.val.field
    letI : BorelSpace F.val.field := ⟨rfl⟩
    letI : BorelSpace E.val.field := ⟨rfl⟩
    a.line.roots = [.su F E] ∧
    ∃ quad : Algebra.IsQuadraticExtension F.val.field E.val.field,
      letI := quad
      ∃ dy : AdditiveHaarMeasure (TraceZero F.val.field E.val.field),
        let ψF := traceCharacter K A F.val F.property ψ
        let ψE := traceCharacter K F.val E.val h ψF
        let dz := (ν E).val
        LineSelfDual ψF dy ∧
        ∃ (χ : FieldCharacter K E.val) (τ : ContinuousMonoidHom (normOne F.val.field E.val.field) ℂˣ)
          (η : FieldCharacter K F.val), (∀ a, ‖(χ a : ℂ)‖ = 1) ∧ (∀ a, ‖(τ a : ℂ)‖ = 1) ∧
          IsNormSign E.val.field η ∧
          let s : ℂ := a.multiple.val * t
          a.grades = unitaryGrades K A e ε (oppositeCharacter K A ψ) (oppositeMeasure K A ψ μ)
            F E (inducingChar χ τ) (restrictChar F.val.field χ * η) ∧
          0 < s.re ∧ s.re < 1 / 2 ∧ ∃ u : E.val.field, ψE.complex u ≠ 1 ∧
          ∃ c : RankOneChart N N' w ξ (SU21.w F.val.field E.val.field)
            (fun b : E.val.field × TraceZero F.val.field E.val.field => n b.1 b.2)
            (dz.measure.prod dy.measure),
            c.read ℓ f ∈ induced s χ τ ∧
            c.JacquetValue ℓ (SU21.w F.val.field E.val.field) (fun b => ψE.complex (-b.1)) f z ∧
            c.JacquetValue ℓ (SU21.w F.val.field E.val.field) (fun b => ψE.complex (-b.1))
              (fun x => j (x * c.ι (n u 0)) - j x) ((ψE.complex u - 1) * z')

set_option maxHeartbeats 1600000 in
include hj in
open SU21 in
theorem unitary_restriction (hc : UnitaryChart (N := N) (N' := N') (w := w) (ξ := ξ)
    K A e ε ψ μ ν F a t ℓ f j z z' E h) :
    a.coefficient (conjugate K A e ε hε ψ μ ν) t * z' = z := by
  let : Algebra (Padic p) F.val.field := (F.val.asPadicField (p := p)).algebra
  let : Algebra (Padic p) E.val.field := (E.val.asPadicField (p := p)).algebra
  let : Algebra F.val.field E.val.field := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower (Padic p) F.val.field E.val.field := IsScalarTower.of_algebraMap_eq' rfl
  let := (fieldData K F.val).topology
  let := (fieldData K F.val).valuativeRel
  let := (fieldData K F.val).localField
  let := (fieldData K E.val).topology
  let := (fieldData K E.val).valuativeRel
  let := (fieldData K E.val).localField
  let : CharZero F.val.field := extensionCharZero (F.val.asPadicField (p := p))
  let : CharZero E.val.field := extensionCharZero (E.val.asPadicField (p := p))
  let : IsModuleTopology F.val.field E.val.field :=
    PadicField.padicTowerModuleTopology p (F.val.asPadicField (p := p)) (E.val.asPadicField (p := p))
  let := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  let := LocalFieldTopology.totallyDisconnectedSpace E.val.field
  let := borel F.val.field
  let := borel E.val.field
  have : BorelSpace F.val.field := ⟨rfl⟩
  have : BorelSpace E.val.field := ⟨rfl⟩
  obtain ⟨hr, quad, dy, hdy, χ, τ, η, hχ, hτ, hη, hgrades, hs, hs', u, hu, c, hf, hz, hz'⟩ := hc
  let ψF := traceCharacter K A F.val F.property ψ
  let ψE := traceCharacter K F.val E.val h ψF
  let dz := (ν E).val
  let s : ℂ := a.multiple.val * t
  have htop := SU21.line_topology' (F := F.val.field) (E := E.val.field)
  have : LocallyCompactSpace (TraceZero F.val.field E.val.field) := htop.1
  have : SecondCountableTopology (TraceZero F.val.field E.val.field) := htop.2
  have hc := (((unitary_coefficient K A e ε hε ψ μ ν F E h a.line hr dy hdy
    χ τ η hχ hτ hη).2.1 s hs hs').2 u hu _).mpr rfl _ hf
  rw [ShahidiStep.coefficient, hgrades]
  exact restricted_unitary ℓ f j hj z z' dz dy ψE u hu c hz hz' _ hc

/-- Local data at one vector for one simple reflection. All parameters except the
spectral variable and the prescribed step may be recovered from a chart. -/
def HasRankOneChart (ρ : Representation ℂ M V) (N N' : Subgroup H) (w : H)
    [MeasurableSpace (WeylQuotient N N' w)] (ξ : Measure (WeylQuotient N N' w)) : Prop :=
  ∃ (F : InversionField K A) (ℓ : SmoothDual ρ),
    SplitChart (N := N) (N' := N') (w := w) (ξ := ξ) K A e ε ψ μ ν F a t ℓ f j z z' ∨
    ∃ (E : InversionField K A) (h : F.val.field ≤ E.val.field),
      UnitaryChart (N := N) (N' := N') (w := w) (ξ := ξ) K A e ε ψ μ ν F a t ℓ f j z z' E h

include hj in
theorem restriction (hc : HasRankOneChart K A e ε ψ μ ν a t f j z z' ρ N N' w ξ) :
    a.coefficient (conjugate K A e ε hε ψ μ ν) t * z' = z := by
  obtain ⟨F, ℓ, hc | ⟨E, h, hc⟩⟩ := hc
  · exact split_restriction K A e ε hε ψ μ ν F a t ℓ f j hj z z' hc
  · exact unitary_restriction K A e ε hε ψ μ ν F a t ℓ f j hj z z' E h hc

end InversionField

end Langlands.Endoscopy.GenericIntertwining
