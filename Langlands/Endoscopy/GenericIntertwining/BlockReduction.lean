import Langlands.Endoscopy.GenericIntertwining.BlockApplication
import Langlands.Endoscopy.GenericIntertwining.WeylReduction
import Langlands.Representation.NormalizedIntertwining.CocycleIdentity

/-! # Whittaker comparison from a reduction of the Weyl integral -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter GeneralLinear NormalizedIntertwining HarmonicAnalysis Classification BlockModels
open scoped _root_.Topology

universe u v z

section Models

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D E : Parabolic G}

omit [MeasurableSpace G] in
theorem Parabolic.map_map_symm (D : Parabolic G) {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {π : Representation ℂ D.M V} {σ : Representation ℂ D.M V'}
    (e : π.Equiv σ) (f : D.sections σ) : D.map e (D.map e.symm f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact e.apply_symm_apply (D.eval σ f g)

/-- The analytic Jacquet inputs on a line, independent of the choice of
maximal steps or any formula for their local coefficients. -/
structure Lift.LineEvaluations (w : Lift D E) (π : ℂ → Representation ℂ D.M V)
    (J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))) where
  U : Subgroup G
  χ : U →* ℂˣ
  K : Subgroup G
  cell : JacquetCell U
  ω : Module.Dual ℂ V
  Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z))
  Ωw : ∀ z, Whittaker.functionals U χ (E.ind (w.act (π z)))
  S : Set ℂ
  A : Set ℂ
  source : cell.Continues χ D K π ω Ω S A
  mero : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
    MeromorphicOn (fun z => (Ωw z).val (J z (f z))) S
  regular : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
    ContinuousAt (fun z => (Ωw z).val (R z (f z))) 0

/-- A reduction on the initial region supplies the entire ordered coefficient
identity, including all changes of representatives. -/
def Lift.LineEvaluations.of_reduction [SecondCountableTopology G]
    {w : Lift D E} {π : ℂ → Representation ℂ D.M V}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}
    (x : w.LineEvaluations π J R) {s : ℂ} (hs : s ∈ x.S) {C : ℂ → List ℂ}
    (hr : ∀ᶠ z in 𝓝[≠] s, w.HasReduction (π z) (J z) (x.Ω z) (x.Ωw z) (C z)) :
    w.Evaluations π J R (fun z => (C z).prod) :=
  ⟨x.U, x.χ, x.K, x.cell, x.ω, x.Ω, x.Ωw, x.S, x.A, s, x.source, hs,
    hr.mono fun _ h => h.coefficient, x.mero, x.regular⟩

end Models

namespace BlockLine.Operators

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} {B : BlockShape N}
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}

set_option maxHeartbeats 1200000 in
/-- At the identity the target functional is the source pulled back along
the canonical reindexing. No reduction into positive-length steps is needed. -/
theorem one (X : Operators.{u,v} ν 1 π) {U : Subgroup (GeneralLinear N F.Carrier)}
    {χ : U →* ℂˣ} (Ω : Whittaker.functionals U χ ((standard F B).ind (leviAction F B π 0))) :
    (weyl F B 1).WhittakerEquation (leviAction F B π 0) (atParameter X.R 0) Ω
      (Whittaker.functionalsComap ((standard F B).map (reindex F B 1 π 0)) Ω) := by
  have h : X.R.value 0 = inducedIdentity π 0 (σ := 1) rfl := by
    rw [RationalFamily.value, normalized_num_of_eq_one ψ ν π (σ := 1) rfl X.R X.presentation.normalized,
      smul_smul, inv_mul_cancel₀ X.presentation.regular, one_smul]
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := (source F B π 0).toLinearEquiv.surjective f
  change Ω.val ((standard F B).map (reindex F B 1 π 0)
    (operator F B 1 π 0 (X.R.value 0) (source F B π 0 g))) = Ω.val (source F B π 0 g)
  rw [h, operator_source]
  exact congrArg Ω.val ((standard F B).map_map_symm (reindex F B 1 π 0) (source F B π 0 g))

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

variable [MeasurableSpace (GeneralLinear N F.Carrier)]
  {X : Operators.{u,v} ν w π} {d : Fin B.length → ℂ} {l : List (Fin B.length × Fin B.length)}

/-- The Jacquet continuation and regularity inputs for the actual block families. -/
abbrev Line (X : Operators.{u,v} ν w π) (d : Fin B.length → ℂ) :=
  (weyl F B w).LineEvaluations (fun t => leviAction F B π (parameter d t))
    (fun t => atParameter X.J (parameter d t)) (fun t => atParameter X.R (parameter d t))

/-- A reduction to the given maximal coefficients on a punctured neighborhood
in the continuation domain. -/
def Reduces (X : Operators.{u,v} ν w π) (x : X.Line d)
    (l : List (Fin B.length × Fin B.length)) : Prop :=
  ∃ s ∈ x.S, ∀ᶠ t in 𝓝[≠] s, (weyl F B w).HasReduction (leviAction F B π (parameter d t))
    (atParameter X.J (parameter d t)) (x.Ω t) (x.Ωw t)
    (l.map (fun a => coefficient F d X.L X.D X.e a t))

/-- Ordinary matching after reduction to maximal coefficients. -/
theorem stable_of_reduction (x : X.Line d) (hr : X.Reduces x l) (hl : l.Nodup)
    (hi : l.toFinset = permutationInversions B.length w) (hd : Positive w d)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (π (w i))) :
    (weyl F B w).WhittakerEquation (leviAction F B π (parameter d 0))
      (atParameter X.R (parameter d 0)) (x.Ω 0) (x.Ωw 0) := by
  obtain ⟨s, hs, h⟩ := hr
  exact stable (X := X) (x.of_reduction hs h) hl hi hd hπ hw

/-- Pinned matching after reduction to maximal coefficients. -/
theorem twisted_of_reduction (hθ : PinnedPairTransport.{u,v,z}) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c) (x : X.Line d) (hr : X.Reduces x l) (hl : l.Nodup)
    (hi : l.toFinset = permutationInversions B.length w) (hd : Positive w d)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (SmoothRep.pullback
      (glTwistContinuous c (B.size (w i).rev) hc hcont) (π (w i).rev))) :
    (weyl F B w).WhittakerEquation (leviAction F B π (parameter d 0))
      (atParameter X.R (parameter d 0)) (x.Ω 0) (x.Ωw 0) := by
  obtain ⟨s, hs, h⟩ := hr
  exact twisted (X := X) hθ c hc hcont (x.of_reduction hs h) hl hi hd hπ hw

end BlockLine.Operators

end Langlands.Endoscopy.GenericIntertwining
