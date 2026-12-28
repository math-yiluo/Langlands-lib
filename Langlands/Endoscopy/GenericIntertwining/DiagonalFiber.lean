import Langlands.Endoscopy.GenericIntertwining.CellCoordinates
import Langlands.Endoscopy.GenericIntertwining.CellReduction
import Langlands.Endoscopy.GenericIntertwining.UnramifiedAction
import Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison

/-! # Full rank-one cells on a linear unramified family -/

noncomputable section
open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace Langlands.Endoscopy.GenericIntertwining
open HarmonicAnalysis
universe u

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup H} {D P : Parabolic H} {w : Lift D P}
    {I : Type} [Fintype I] {L : D.M →* Multiplicative (I → ℤ)}
    {q : ℝ} {d : I → ℂ} {π₀ : Representation ℂ D.M V}
    {τ : ℂ → Representation ℂ D.M V} {slope : ℂ}

section Diagonal
variable {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F]

/-- A single diagonal action at the origin and the pairing of its height
with the direction of the unramified family. -/
structure DiagonalData (D : Parabolic H) (π₀ : Representation ℂ D.M V)
    (L : D.M →* Multiplicative (I → ℤ)) (q : ℝ) (d : I → ℂ)
    (m : Fˣ → H) (ω : Module.Dual ℂ V) (χ : Fˣ → ℂ) (c : ℂ) : Prop where
  levi : ∀ a, m a ∈ D.M
  base : ∀ a v, ω (π₀ ⟨_, levi a⟩ v) = χ a * ω v
  height : ∀ a,
    -(∑ i, d i * ((Multiplicative.toAdd (L ⟨_, levi a⟩) i : ℤ) : ℂ)) * (Real.log q : ℂ) =
      c * (Real.log (LocalField.residueNormalizedAbsoluteValue F a) : ℂ)

omit [LocallyCompactSpace H] [NonarchimedeanGroup H] in
theorem DiagonalData.eigen {m : Fˣ → H} {χ : Fˣ → ℂ} {ω : Module.Dual ℂ V} {n : ℕ}
    (h : DiagonalData D π₀ L q d m ω χ (n * slope))
    (hτ : τ = fun z => unramifiedTwist π₀ L q (fun i => z * d i)) (z : ℂ) (a : Fˣ) (v : V) :
    ω (τ z ⟨_, h.levi a⟩ v) = χ a * TateRecovery.absPower a (n * (slope * z)) * ω v := by
  have e : (unramifiedCharacter L q (fun i => z * d i) ⟨_, h.levi a⟩ : ℂ) =
      TateRecovery.absPower a (n * (slope * z)) := by
    change Complex.exp _ = Complex.exp _
    apply congrArg Complex.exp
    rw [show -(∑ i, z * d i * ((Multiplicative.toAdd (L ⟨_, h.levi a⟩) i : ℤ) : ℂ)) *
        (Real.log q : ℂ) =
        z * (-(∑ i, d i * ((Multiplicative.toAdd (L ⟨_, h.levi a⟩) i : ℤ) : ℂ)) *
          (Real.log q : ℂ)) by simp only [mul_assoc, ← Finset.mul_sum]; ring, h.height]
    ring
  rw [hτ]
  change ω ((unramifiedCharacter L q (fun i => z * d i) ⟨_, h.levi a⟩ : ℂ) •
    π₀ ⟨_, h.levi a⟩ v) = _
  rw [map_smul, smul_eq_mul, h.base, e]
  ring

end Diagonal

variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace w.domain]
    {ξ : Measure w.domain} {y : w.JacquetLine K τ}

/-- A common measured cell and inducing functional on the two sides.
The Jacquet integrals may continue from different open sets. -/
structure Lift.JacquetLine.FullLine (y : w.JacquetLine K τ) (ξ : Measure w.domain)
    (π₀ : Representation ℂ D.M V) (L : D.M →* Multiplicative (I → ℤ))
    (q : ℝ) (d : I → ℂ) : Prop where
  twist : τ = fun z => unramifiedTwist π₀ L q (fun i => z * d i)
  source : D.toLevi.HeightData K L
  target : w.pullback.HeightData K L
  full : y.left.Full w ξ
  same : y.right = y.left
  smooth : IsSmoothVector (τ 0).dual y.ω
  functional : y.ωw = y.ω

omit [BorelSpace H] in
theorem Lift.JacquetLine.FullLine.smoothAt (b : y.FullLine ξ π₀ L q d) (z : ℂ) :
    IsSmoothVector (τ z).dual y.ω := by
  let M₀ : OpenSubgroup D.M :=
    { toSubgroup := K.subgroupOf D.M, isOpen' := b.source.isOpen.preimage continuous_subtype_val }
  have hM₀ : ∀ m ∈ M₀, L m = 1 := by
    intro m hm
    have h := b.source.trivial ⟨m, D.split.levi_le m.2⟩ hm
    change L (D.split.projection ⟨m, D.split.levi_le m.2⟩) = 1 at h
    rwa [D.split.projection_levi] at h
  have hs := b.smooth
  generalize y.ω = ω at hs ⊢
  rw [b.twist] at hs ⊢
  exact isSmoothVector_dual_unramifiedTwist M₀ hM₀ hs

namespace InversionField

open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.NonabelianSystem GroupScheme.SplitExistence
open private SU21.line_topology' from Langlands.Endoscopy.SU21.JacquetProof

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.secondCountableTopology

variable {p : ℕ} [Fact p.Prime] (k : PadicField.{u} p) (A : Extension k)
    (e : ReciprocityFamily k) (ε : Assignment.{u,u} k)
    (ψ : AdditiveCharacter k A) (μ : SelfDualMeasure k A ψ)
    (ν : ∀ R : InversionField k A, SelfDualMeasure k R.val
      (traceCharacter k A R.val R.property ψ))
    (F E : InversionField k A) (h : F.val.field ≤ E.val.field)
    (a : ShahidiStep (InversionField k A)) (slope : ℂ) (y : w.JacquetLine K τ)
    (π₀ : Representation ℂ D.M V) (L : D.M →* Multiplicative (I → ℤ))
    (q : ℝ) (d : I → ℂ)

private theorem characteristic (T : PadicField.{u} p) : CharZero T.Carrier :=
  Algebra.charZero_of_charZero (Padic p) T.Carrier

/-- One split root with the given grade, one measured coordinate and
source diagonal data independent of the varying parameter. -/
def FullSplit : Prop :=
  letI := (fieldData k F.val).topology
  letI := (fieldData k F.val).valuativeRel
  letI := (fieldData k F.val).localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  letI := borel F.val.field
  letI : BorelSpace F.val.field := ⟨rfl⟩
  a.line.roots = [.sl F] ∧
  ∃ η : FieldCharacter k F.val, (∀ x, ‖(η x : ℂ)‖ = 1) ∧
    let φ := traceCharacter k A F.val F.property ψ
    let dx := (ν F).val
    a.grades = [monomial k A e ε (oppositeCharacter k A ψ) (oppositeMeasure k A ψ μ)
      F η 1 one_pos] ∧
    ∃ ι : SL2.G F.val.field →* H, Nonempty (SplitCell y.left y.ρ ι φ dx) ∧
      DiagonalData D π₀ L q d (fun x => ι (sl2Diag x)) y.ω (fun x => η x)
        (a.multiple.val * slope)

open SU21 GroupScheme.SU3Root

/-- A multipliable root with its two grades and the middle character on
the source torus. Both radicals will use the self-dual product measure. -/
def FullUnitary : Prop :=
  letI : Algebra (Padic p) F.val.field := (F.val.asPadicField (p := p)).algebra
  letI : Algebra (Padic p) E.val.field := (E.val.asPadicField (p := p)).algebra
  letI : Algebra F.val.field E.val.field := (IntermediateField.inclusion h).toAlgebra
  letI : IsScalarTower (Padic p) F.val.field E.val.field := IsScalarTower.of_algebraMap_eq' rfl
  letI := (fieldData k F.val).topology
  letI := (fieldData k F.val).valuativeRel
  letI := (fieldData k F.val).localField
  letI := (fieldData k E.val).topology
  letI := (fieldData k E.val).valuativeRel
  letI := (fieldData k E.val).localField
  letI : CharZero F.val.field := characteristic (F.val.asPadicField (p := p))
  letI : CharZero E.val.field := characteristic (E.val.asPadicField (p := p))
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
      let ψF := traceCharacter k A F.val F.property ψ
      let ψE := traceCharacter k F.val E.val h ψF
      let dx := (ν E).val
      LineSelfDual ψF dy ∧
      ∃ (χ : FieldCharacter k E.val) (δ : ContinuousMonoidHom (normOne F.val.field E.val.field) ℂˣ)
        (η : FieldCharacter k F.val), (∀ x, ‖(χ x : ℂ)‖ = 1) ∧ (∀ x, ‖(δ x : ℂ)‖ = 1) ∧
        IsNormSign E.val.field η ∧
        a.grades = unitaryGrades k A e ε (oppositeCharacter k A ψ) (oppositeMeasure k A ψ μ)
          F E (inducingChar χ δ) (restrictChar F.val.field χ * η) ∧
        ∃ ι : SU21.group F.val.field E.val.field →* H,
          Nonempty (UnitaryCell y.left y.ρ ι ψE dx dy) ∧
          DiagonalData D π₀ L q d (fun x => ι (m F.val.field E.val.field x)) y.ω
            (fun x => (χ x : ℂ) * (δ ((ratio F.val.field x)⁻¹) : ℂ))
            (a.multiple.val * slope)

variable {k A e ε ψ μ ν F E h a slope y π₀ L q d} {z : ℂ}
    [SecondCountableTopology H] [BorelSpace w.domain]

theorem FullSplit.models (b : y.FullLine ξ π₀ L q d)
    (r : FullSplit k A e ε ψ μ ν F a slope y π₀ L q d)
    (hs : 0 < (a.multiple.val * (slope * z)).re)
    (hs' : (a.multiple.val * (slope * z)).re < 1) :
    SplitModels k A e ε ψ μ ν F a (slope * z) y ξ z := by
  let := (fieldData k F.val).topology
  let := (fieldData k F.val).valuativeRel
  let := (fieldData k F.val).localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  let := borel F.val.field
  have : BorelSpace F.val.field := ⟨rfl⟩
  obtain ⟨hr, η, hη, hg, ι, ⟨c⟩, hd⟩ := r
  obtain ⟨u, hi, hu, hu'⟩ := c.coordinates (π := τ z) (η := η) b.full hd.levi
    (hd.eigen b.twist z)
  refine ⟨hr, η, hη, hg, hs, hs', ⟨y.ω, b.smoothAt z⟩, u, rfl, b.functional, ?_, ?_, hu, hu'⟩
  · rw [hi]; exact ⟨c⟩
  · rw [hi, b.same]; exact ⟨c⟩

theorem FullUnitary.models (b : y.FullLine ξ π₀ L q d)
    (r : FullUnitary k A e ε ψ μ ν F E h a slope y π₀ L q d)
    (hs : 0 < (a.multiple.val * (slope * z)).re)
    (hs' : (a.multiple.val * (slope * z)).re < 1 / 2) :
    UnitaryModels k A e ε ψ μ ν F E h a (slope * z) y ξ z := by
  let : Algebra (Padic p) F.val.field := (F.val.asPadicField (p := p)).algebra
  let : Algebra (Padic p) E.val.field := (E.val.asPadicField (p := p)).algebra
  let : Algebra F.val.field E.val.field := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower (Padic p) F.val.field E.val.field := IsScalarTower.of_algebraMap_eq' rfl
  let := (fieldData k F.val).topology
  let := (fieldData k F.val).valuativeRel
  let := (fieldData k F.val).localField
  let := (fieldData k E.val).topology
  let := (fieldData k E.val).valuativeRel
  let := (fieldData k E.val).localField
  let : CharZero F.val.field := characteristic (F.val.asPadicField (p := p))
  let : CharZero E.val.field := characteristic (E.val.asPadicField (p := p))
  let : IsModuleTopology F.val.field E.val.field :=
    PadicField.padicTowerModuleTopology p (F.val.asPadicField (p := p)) (E.val.asPadicField (p := p))
  let := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  let := LocalFieldTopology.totallyDisconnectedSpace E.val.field
  let := borel F.val.field
  let := borel E.val.field
  have : BorelSpace F.val.field := ⟨rfl⟩
  have : BorelSpace E.val.field := ⟨rfl⟩
  obtain ⟨hr, quad, dy, hdy, χ, δ, η, hχ, hδ, hη, hg, ι, ⟨c⟩, hd⟩ := r
  have htop := SU21.line_topology' (F := F.val.field) (E := E.val.field)
  have : LocallyCompactSpace (TraceZero F.val.field E.val.field) := htop.1
  have : SecondCountableTopology (TraceZero F.val.field E.val.field) := htop.2
  obtain ⟨u, hi, hu, hu'⟩ := c.coordinates (π := τ z) (η := χ) (δ := δ) b.full hd.levi
    (hd.eigen b.twist z)
  refine ⟨hr, quad, dy, hdy, χ, δ, η, hχ, hδ, hη, hg, hs, hs',
    ⟨y.ω, b.smoothAt z⟩, u, rfl, b.functional, ?_, ?_, hu, hu'⟩
  · rw [hi]; exact ⟨c⟩
  · rw [hi, b.same]; exact ⟨c⟩

/-- A common strip suffices for either shape of rank-one step. -/
theorem fiber_of_diagonal (b : y.FullLine ξ π₀ L q d) (hz : z ∈ y.S)
    (hs : 0 < (a.multiple.val * (slope * z)).re)
    (hs' : (a.multiple.val * (slope * z)).re < 1 / 2)
    (hr : FullSplit k A e ε ψ μ ν F a slope y π₀ L q d ∨
      ∃ (E : InversionField k A) (h : F.val.field ≤ E.val.field),
        FullUnitary k A e ε ψ μ ν F E h a slope y π₀ L q d) :
    CellFiber k A e ε ψ μ ν w K ξ a (slope * z) (τ z) (y.Ω z).val (y.Ωw z).val := by
  refine CellFiber.line π₀ L q (fun z i => z * d i) τ b.twist
    (fun i z _ => analyticAt_id.mul analyticAt_const) ?_ ?_ y z hz F ?_
  · rw [b.twist]
    exact (b.source.picture π₀ q (fun z i => z * d i)).extensions
  · rw [b.twist]
    exact (b.target.picture π₀ q (fun z i => z * d i)).extensions
  · rcases hr with r | ⟨E, h, r⟩
    · exact .inl (r.models b hs (hs'.trans (by norm_num)))
    · exact .inr ⟨E, h, r.models b hs hs'⟩

end InversionField
end Langlands.Endoscopy.GenericIntertwining
