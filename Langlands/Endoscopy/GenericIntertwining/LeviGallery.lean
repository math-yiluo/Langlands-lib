import Langlands.Endoscopy.GenericIntertwining.TransverseGallery
import Langlands.Endoscopy.GenericIntertwining.HeightExtension
import Langlands.Endoscopy.GenericIntertwining.RootLeviCoordinates

/-! # The joint comparison from the geometry of root Levis -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining
namespace PairAssembly.WeylWeights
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

/-- The character extension condition for each unique separating Levi. -/
def CentralExtensions (W : x.WeylWeights w d l k ι η)
    (A : D.M →* _root_.Multiplicative (ι → ℤ)) : Prop :=
  ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    ∀ T, separatingLevis W.std D.M Q R = {T} → Q.ExtendsCentral R A W.frame T W.wt

/-- Split-center and character conditions for the same-Levi chamber system. -/
structure LeviGeometry (W : x.WeylWeights w d l k ι η)
    (A : D.M →* _root_.Multiplicative (ι → ℤ)) : Prop where
  weights : ∀ i, W.wt i ∈ W.L.splitCenter
  compact : ∀ Q ∈ parabolicsWithLevi W.std D.M, Jacquet.Localization.IsLimitOfCompactSubgroups Q.N
  roots : ∀ T, IsRootLevi W.std D.M T → SplitLevis W.std D.M T W.frame W.L
  extend : W.CentralExtensions A

namespace UnramifiedGallery
variable [SecondCountableTopology G] (C : W.UnramifiedGallery K π A q J U χ)

local notation "S" => parabolicsWithLevi W.std D.M
local notation "ρ" => W.twists π A q

theorem transverse_of_levi (h : W.LeviGeometry A) : C.Transverse := by
  intro Q hQ R hR hd
  change (separatingLevis W.std D.M Q R).ncard = 1 at hd
  obtain ⟨T, hT⟩ := Set.ncard_eq_one.mp hd
  have hm : T ∈ separatingLevis W.std D.M Q R := hT.symm ▸ Set.mem_singleton T
  obtain ⟨α, hc⟩ := (h.roots T hm.1).coordinate hm.1
  have he := (C.gallery.centered α hc.1).1
  refine ⟨wallProjection (α ∘ W.wt) W.direction, ?_, ?_, ?_⟩
  · exact wallProjection.section_eq (a := α ∘ W.wt) (d := W.direction) he
  · exact (h.extend Q hQ R hR T hT).radicalHeight (h.compact Q hQ) (h.compact R hR)
      (C.height Q hQ) hc h.weights he
  · exact fun _ hb => hc.preserves h.weights W.partition hQ hR hT hb he

include C in
theorem joint_of_levi (hS : Set.Finite S) (h : W.LeviGeometry A) :
    ∃ B, IsNormalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer 0 B :=
  (C.exists_joint_iff hS).mpr ((C.transverse_of_levi h).regularWalls C hS)

theorem levi_ordinary (y : w.JacquetLine K' ρ) (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hS : Set.Finite S) (hg : W.LeviGeometry A)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' 1) (t : C.gallery.target.WindowChange y.right K' w.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w.WhittakerEquation (ρ 0) (W.jointOperator K π A q J) (y.Ω 0) (y.Ωw 0) :=
  (joint_ordinary_iff y C (C.joint_of_levi hS hg) h hl he hL s t).mpr
    (ht.one.trans hs.one.symm)

theorem levi_exceptional {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} (ε : Conjugator D P')
    (y : (ε.residual w₀).JacquetLine K' (fun z => ε.toLift.act (W.twists π A q z)))
    (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hS : (parabolicsWithLevi W.std D.M).Finite) (hg : W.LeviGeometry A)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' ε.rep)
    (t : C.gallery.target.WindowChange y.right K' w₀.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.jointOperator K π A q J)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) :=
  (joint_exceptional_iff ε y C (C.joint_of_levi hS hg) h hl he hL s t).mpr
    (ht.one.trans hs.one.symm)

end UnramifiedGallery
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
