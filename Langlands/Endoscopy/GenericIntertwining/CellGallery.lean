import Langlands.Endoscopy.GenericIntertwining.CellWall
import Langlands.Endoscopy.GenericIntertwining.CellSpecialization

/-! # The normalized Weyl operator from measured chamber calculations -/

noncomputable section
open Filter Topology
open scoped Classical ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily RationalWeyl Whittaker

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K U : Subgroup G} {χ : U →* ℂˣ} {D P : Parabolic G} {w : Lift D P}
    [LocallyCompactSpace D.M] {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*} {σ : SignedPermutation m}
    {π : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {x : PairAssembly.{u,v} F (ConductorExponent.base F) m}
    {W : x.WeylWeights w d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}

/-- One common-Levi family, one measured cell per chamber, and an integral
calculation on each adjacent step increasing the distance from the source. -/
structure CellGallery (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : Representation ℂ D.M V) (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ)
    (T : ∀ z, SameLeviFamily D.M (W.twists π A q z)) (U : Subgroup G) (χ : U →* ℂˣ) where
  inner : InvariantPositiveForm π
  smooth : IsSmooth π
  real : ∀ i, conj (W.direction i) = W.direction i
  centered : ∀ β ∈ positiveWeights W.L, blockExponent W.wt β W.direction ≠ 0 ∧
    Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) ∧
    Nonempty (CenteredDecomposition (W.pair β))
  height : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.HeightData K A
  meromorphic : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) (W.twists π A q) T
  chambers : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P
  overlaps : AccumulatingProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
    (W.twists π A q) T
  cell : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.ChamberCell K (W.twists π A q) U χ
  edge : ∀ Q, ∀ hQ : Q ∈ parabolicsWithLevi W.std D.M,
    ∀ R, ∀ hR : R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 →
    chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
    W.CellWall T (cell Q hQ) (cell R hR)

namespace CellGallery
variable (C : W.CellGallery K π A q T U χ)
local notation "ρ" => W.twists π A q

def source : D.toLevi.ChamberCell K ρ U χ :=
  C.cell D.toLevi (framed_membership w W.source W.target).1

def target : w.pullback.ChamberCell K ρ U χ :=
  C.cell w.pullback (framed_membership w W.source W.target).2

def test (Q : LeviParabolic D.M) : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (ρ z)) :=
  if h : Q ∈ parabolicsWithLevi W.std D.M then (C.cell Q h).form else 0

theorem test_eq {Q : LeviParabolic D.M} (hQ : Q ∈ parabolicsWithLevi W.std D.M) :
    C.test Q = (C.cell Q hQ).form := dite_eq_left hQ

include C in
theorem dual {Q : LeviParabolic D.M} (hQ : Q ∈ parabolicsWithLevi W.std D.M)
    (β : Weight W.n) (hb : β ∈ nilradicalWeights W.frame W.L Q.P) :
    Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) := by
  by_cases hp : β ∈ positiveWeights W.L
  · exact (C.centered β hp).2.1
  have hD := (framed_membership w W.source W.target).1
  have hh := W.opposite_of_signed (Q := Q) (R := D.toLevi) (C.chambers Q hQ) (C.chambers _ hD)
  have hn : β ∉ nilradicalWeights W.frame W.L D.P := W.source_weights.symm ▸ hp
  have hβ := (Finset.mem_sdiff.mp ((hh β).mp (Finset.mem_sdiff.mpr ⟨hb, hn⟩))).1
  change -β ∈ nilradicalWeights W.frame W.L D.P at hβ
  rw [W.source_weights] at hβ
  obtain ⟨i⟩ := (C.centered (-β) hβ).2.1
  rw [neg_neg] at i
  exact ⟨Conventions.oppositeDual i⟩

/-- The tests from different edges agree exactly because only the chamber
is used to choose the form. -/
def aligned : W.AlignedWalls K ρ T C.source.form C.target.form where
  test := C.test
  source := C.test_eq (framed_membership w W.source W.target).1
  target := C.test_eq (framed_membership w W.source W.target).2
  chambers := C.chambers
  overlaps := C.overlaps
  edge Q hQ R hR h₁ h₂ := by
    have hr (P) (h : P ∈ parabolicsWithLevi W.std D.M) :=
      (C.height P h).regular π q W.twist (fun _ => analyticAt_const.mul analyticAt_id)
    refine ⟨(C.edge Q hQ R hR h₁ h₂).tests (W.opposite_of_signed (C.chambers Q hQ)
      (C.chambers R hR)) (fun β hb => C.dual hQ β (Finset.mem_sdiff.mp hb).1)
      (hr Q hQ) (hr R hR) (C.meromorphic Q hQ R hR) (C.meromorphic R hR Q hQ), ?_⟩
    intro _
    rw [C.test_eq hQ, C.test_eq hR]
    exact ⟨rfl, .same, .same⟩

variable [SecondCountableTopology G]

include C in
theorem normalized : IsNormalizedValue K (parabolicsWithLevi W.std D.M) ρ T W.normalizer 0
    (normalizedValue K (parabolicsWithLevi W.std D.M) ρ T W.normalizer 0) := by
  let K' : OpenSubgroup G := ⟨K, C.source.continues.isOpen⟩
  obtain ⟨b⟩ := measuredAdjacency (W := W) (K := K') (T := T) C.source.continues.compact
    C.inner C.smooth C.real C.centered C.height C.meromorphic
    (fun Q hQ R hR h₁ h₂ => (C.edge Q hQ R hR h₁ h₂).calculation.paired)
  exact isNormalizedValue_choice (b.reflected C.aligned).exists_value

theorem value (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (hL : W.L.Standard) : W.base * C.target.form 0
      (normalizedValue K (parabolicsWithLevi W.std D.M) ρ T W.normalizer 0
        D.toLevi w.pullback (C.source.test 0)) = 1 := by
  have hc := C.aligned.coefficient (fun Q hQ => (C.height Q hQ).picture π q W.twist)
    (fun Q hQ => (C.height Q hQ).regular π q W.twist (fun _ => analyticAt_const.mul analyticAt_id))
    C.meromorphic hL
  obtain ⟨h₁, h₂⟩ := framed_membership w W.source W.target
  rw [← W.correction_zero]
  exact C.source.specialize C.target h₁ h₂ hc (x.factors.table.limit d h.stable hl he)
    C.normalized W.analytic W.ambient_cancellation

theorem ordinary_iff (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (hL : W.L.Standard) (Ω : functionals U χ (D.ind (ρ 0)))
    (Ωw : functionals U χ (P.ind (w.act (ρ 0)))) :
    w.WhittakerEquation (ρ 0) (W.ambientOperator K ρ T) Ω Ωw ↔
      Ωw.val (w.translatedTest C.target) = Ω.val (C.source.test 0) :=
  w.whittaker_iff_windows C.source C.target (C.value h hl he hL) Ω Ωw

theorem exceptional_iff {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}
    (C : W.CellGallery K π A q T U χ) (ε : Conjugator D P')
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (Ωε : functionals U χ (P'.ind (ε.toLift.act (W.twists π A q 0))))
    (Ωw : functionals U χ (D.ind (w₀.act (W.twists π A q 0)))) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T) Ωε Ωw ↔
      Ωw.val (w₀.translatedTest C.target) = Ωε.val (ε.left (W.twists π A q 0) (C.source.test 0)) :=
  w₀.exceptional_iff_windows C.source ε C.target (C.value h hl he hL) Ωε Ωw

/-- The target form obtained by transporting the measured chamber form. -/
def targetForm : functionals U χ (P.ind (w.act (ρ 0))) :=
  functionalsComap (w.transports_pullback.conjugator.left (ρ 0)).symm.toIntertwiningMap
    (C.target.Ω 0)

omit [SecondCountableTopology G] in
theorem targetForm_one : C.targetForm.val (w.translatedTest C.target) = 1 := by
  let e := w.transports_pullback.conjugator.left (ρ 0)
  change C.target.form 0 (e.symm (e (C.target.test 0))) = 1
  rw [Representation.Equiv.symm_apply_apply]
  exact C.target.one C.target.continues.zero

theorem ordinary (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (hL : W.L.Standard) :
    w.WhittakerEquation (ρ 0) (W.ambientOperator K ρ T) (C.source.Ω 0) C.targetForm :=
  (C.ordinary_iff h hl he hL _ _).mpr
    (C.targetForm_one.trans (C.source.one C.source.continues.zero).symm)

def conjugatedForm {P' : Parabolic G} (ε : Conjugator D P') :
    functionals U χ (P'.ind (ε.toLift.act (ρ 0))) :=
  functionalsComap (ε.left (ρ 0)).symm.toIntertwiningMap (C.source.Ω 0)

omit [SecondCountableTopology G] in
theorem conjugatedForm_one {P' : Parabolic G} (ε : Conjugator D P') :
    (C.conjugatedForm ε).val (ε.left (ρ 0) (C.source.test 0)) = 1 := by
  change C.source.form 0 ((ε.left (ρ 0)).symm (ε.left (ρ 0) (C.source.test 0))) = 1
  rw [Representation.Equiv.symm_apply_apply]
  exact C.source.one C.source.continues.zero

theorem exceptional {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}
    (C : W.CellGallery K π A q T U χ) (ε : Conjugator D P')
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T)
      (C.conjugatedForm ε) C.targetForm :=
  (C.exceptional_iff ε h hl he hL _ _).mpr (C.targetForm_one.trans (C.conjugatedForm_one ε).symm)

end CellGallery
end Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
