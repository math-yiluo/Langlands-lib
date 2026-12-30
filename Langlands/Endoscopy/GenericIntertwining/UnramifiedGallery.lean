import Langlands.Endoscopy.GenericIntertwining.RegularDirections
import Langlands.Endoscopy.GenericIntertwining.WindowChange

/-! # The two measured equations from the full unramified family -/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily Whittaker

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K U K' : Subgroup G} {χ : U →* ℂˣ} {D P : Parabolic G} {w : Lift D P}
    [LocallyCompactSpace D.M] {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*} {σ : SignedPermutation m}
    {π : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {x : PairAssembly.{u,u} F (ConductorExponent.base F) m}
    {W : x.WeylWeights w d l k ι η} {J : ∀ s, SameLeviFamily D.M (unramifiedTwist π A q s)}

namespace LeviParabolic.ChamberCell.WindowChange
variable {M : Subgroup G} {Q : LeviParabolic M} {ρ : ℂ → Representation ℂ M V}
    {a : Q.ChamberCell K ρ U χ} {b : JacquetCell U} {g : G}

/-- A change of window preserves volume and its normalized parabolic action
on the seed is compensated by the phase of the new character. -/
structure Matches (c : a.WindowChange b K' g) (ω : Module.Dual ℂ V) : Prop where
  volume : b.μ.real c.support = a.cell.μ.real a.window.carrier
  seed : ω (c.action a.seed) = (c.phase : ℂ) * a.ω a.seed

omit [BorelSpace G] in
theorem Matches.one {c : a.WindowChange b K' g} {ω : Module.Dual ℂ V} (h : c.Matches ω) :
    c.ratio ω = 1 := c.ratio_one h.volume h.seed
end LeviParabolic.ChamberCell.WindowChange

namespace PairAssembly.WeylWeights
variable [SecondCountableTopology G]

/-- Ambient convergence and measured wall data for one regular real line.
The common-Levi family is supplied in all twist parameters. -/
structure UnramifiedGallery (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : Representation ℂ D.M V) (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ)
    (J : ∀ s, SameLeviFamily D.M (unramifiedTwist π A q s)) (U : Subgroup G) (χ : U →* ℂˣ) where
  inner : InvariantPositiveForm π
  smooth : IsSmooth π
  closed : IsClosed (D.M : Set G)
  direction : ι → ℝ
  line : W.direction = fun i => (direction i : ℂ)
  regular : RegularDirection K (parabolicsWithLevi W.std D.M) (unramifiedTwist π A q) J W.wt
    (positiveWeights W.L) direction
  centered : ∀ β ∈ positiveWeights W.L,
    Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) ∧
    Nonempty (CenteredDecomposition (W.pair β))
  height : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.HeightData K A
  chambers : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P
  integrals : ∃ _ : ∀ Q R : LeviParabolic D.M, MeasurableSpace (WeylQuotient Q.N R.N 1),
    ∃ μ : ∀ Q R : LeviParabolic D.M, Measure (WeylQuotient Q.N R.N 1),
      ChamberIntegrals (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
        (unramifiedTwist π A q) J μ
  cell : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.ChamberCell K (W.twists π A q) U χ
  rays : ∀ Q, ∀ hQ : Q ∈ parabolicsWithLevi W.std D.M,
    ∀ R, ∀ hR : R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 →
    chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
    W.RayWall (fun z => J (W.twist z)) (cell Q hQ) (cell R hR)

namespace UnramifiedGallery
variable (C : W.UnramifiedGallery K π A q J U χ)

omit [BorelSpace G] [LocallyCompactSpace D.M] in
include C in
theorem entries : CurveEntries K (parabolicsWithLevi W.std D.M) (unramifiedTwist π A q) W.twist J := by
  have he : W.twist = fun z i => (C.direction i : ℂ) * z := by
    funext z i
    rw [twist, C.line]
  rw [he]
  exact C.regular.1

omit [BorelSpace G] [LocallyCompactSpace D.M] in
include C in
theorem products : LocalProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
    (unramifiedTwist π A q) J := by
  obtain ⟨_, μ, hc⟩ := C.integrals
  have h := C.height D.toLevi (framed_membership w W.source W.target).1
  let M₀ : OpenSubgroup D.M := ⟨K.subgroupOf D.M, h.isOpen.preimage continuous_subtype_val⟩
  have hn : ∀ m ∈ M₀, A m = 1 := by
    intro m h₀
    have hv := h.trivial ⟨m, D.split.levi_le m.2⟩ h₀
    change A (D.split.projection ⟨m, D.split.levi_le m.2⟩) = 1 at hv
    rwa [D.split.projection_levi] at hv
  exact hc.products C.closed (isSmooth_unramifiedTwist C.smooth q M₀ hn)

/-- No one-dimensional convergence chamber or operator product law is required. -/
def gallery : W.CellGallery K π A q (fun z => J (W.twist z)) U χ := by
  apply CellGallery.ofRays W C.inner C.smooth _ _ C.height C.entries.meromorphic C.chambers
    (C.entries.of_local C.products) C.cell C.rays
  · intro i
    rw [C.line, Complex.conj_ofReal]
  · intro β hb
    exact ⟨by rw [C.line]; exact C.regular.2 β hb, C.centered β hb⟩

local notation "ρ" => W.twists π A q

theorem ordinary (y : w.JacquetLine K' ρ) (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' 1) (t : C.gallery.target.WindowChange y.right K' w.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w.WhittakerEquation (ρ 0) (W.ambientOperator K ρ (fun z => J (W.twist z))) (y.Ω 0) (y.Ωw 0) :=
  (CellGallery.ordinary_iff_ratios y C.gallery h hl he hL s t).mpr (ht.one.trans hs.one.symm)

theorem exceptional {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} (ε : Conjugator D P')
    (y : (ε.residual w₀).JacquetLine K' (fun z => ε.toLift.act (W.twists π A q z)))
    (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' ε.rep)
    (t : C.gallery.target.WindowChange y.right K' w₀.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w₀.ExceptionalEquation ε (W.twists π A q 0)
      (W.ambientOperator K (W.twists π A q) (fun z => J (W.twist z)))
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) :=
  (CellGallery.exceptional_iff_ratios ε y C.gallery h hl he hL s t).mpr (ht.one.trans hs.one.symm)

end UnramifiedGallery
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
