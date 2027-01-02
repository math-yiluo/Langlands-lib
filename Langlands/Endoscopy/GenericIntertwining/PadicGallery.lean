import Langlands.Endoscopy.GenericIntertwining.GradedWalls
import Langlands.Endoscopy.GenericIntertwining.PadicFaceWalls
import Langlands.Endoscopy.GenericIntertwining.DeterminantGallery
import Langlands.Representation.NormalizedIntertwining.UnnormalizedGroupData

/-! # Joint normalization and the Whittaker equations for graded p-adic chambers -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining
namespace PairAssembly.WeylWeights
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily Whittaker

universe u g a t v
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K U K' : Subgroup G} {χ : U →* ℂˣ} {D P : Parabolic G} {w : Lift D P}
    [LocallyCompactSpace D.M] {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : Direction m} {l : List (Root m)} {k : Type v} [Field k]
    {ι : Type t} [Fintype ι] {η : Type a} {σ : SignedPermutation m}
    {π : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {x : PairAssembly.{u,u} F (ConductorExponent.base F) m}
    {W : x.WeylWeights w d l k ι η} {J : ∀ s, SameLeviFamily D.M (unramifiedTwist π A q s)}

variable [TopologicalSpace k]

/-- Matrix conditions for the p-adic comparison using common faces of chambers. -/
structure PadicGeometry (W : x.WeylWeights w d l k ι η)
    (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ) : Prop where
  heights : PadicHeights W.frame W.L A q W.wt
  compact : ∀ j, Jacquet.Localization.IsLimitOfCompactSubgroups (W.std j).N
  cones : ChamberCones W.std D.M W.frame W.L
  graded : GradedChambers W.std D.M W.frame W.L

local notation "S" => parabolicsWithLevi W.std D.M
local notation "ρ" => W.twists π A q

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace D.M] in
theorem MatrixGeometry.of_padicHeights (h : PadicHeights W.frame W.L A q W.wt)
    (hn : ∀ j, Jacquet.Localization.IsLimitOfCompactSubgroups (W.std j).N)
    (hr : ∀ T, IsRootLevi W.std D.M T → SplitLevis W.std D.M T W.frame W.L)
    (hp : W.CommonParabolics) : W.MatrixGeometry A q := by
  obtain ⟨qF, t, ht, hx⟩ := h.parameters
  obtain ⟨ν, hv, hc⟩ := ht.order
  obtain ⟨e, hq, he⟩ := ht.power
  refine ⟨ht.read, ⟨t, ν, qF, e, hv, hc, ht.card, hq, he, hx, ht.generation⟩, ?_, hr, hp⟩
  rintro Q ⟨j, b, _, _, hb⟩
  rw [← hb]
  exact NormalizedIntertwining.Unnormalized.isLimitOfCompactSubgroups_conjugateSubgroup b (hn j)

namespace UnramifiedGallery
variable [SecondCountableTopology G] (C : W.UnramifiedGallery K π A q J U χ)

omit [BorelSpace G] [LocallyCompactSpace D.M] in
include C in
theorem detected_of_padic (h : W.PadicGeometry A q) : DetectedWalls W.std D.M W.frame W.L :=
  h.graded.detected h.cones W.faithful C.chambers

variable [IsTopologicalRing k] [T1Space k]
    (hf : AdjacentFaceStatement.{g,a,v}) (hw : PadicFaceWallsStatement.{g,t,a,v})
include hf hw

omit [BorelSpace G] [LocallyCompactSpace D.M] in
include C in
theorem walls_of_padic (h : W.PadicGeometry A q) : AdjacentHeightWalls W.std D.M K A W.frame W.L W.wt := by
  intro Q hQ R hR T hT
  have hd : chamberDistance W.std D.M Q R = 1 := Set.ncard_eq_one.mpr ⟨T, hT⟩
  obtain ⟨β, hb⟩ := C.detected_of_padic h Q hQ R hR hd
  have := h.heights.nonempty_of_weight (Finset.mem_sdiff.mp hb).1
  have hc := hf W.std D.M W.frame W.L C.products.distance W.partition h.cones
  obtain ⟨qF, t, ht, hx⟩ := h.heights.parameters
  obtain ⟨ν, hv, hν⟩ := ht.order
  obtain ⟨e, hq, he⟩ := ht.power
  exact hw W.std D.M K A W.frame W.L W.wt ν t q qF e W.faithful ht.read
    (C.height Q hQ).continuous_height hν hv ht.card hq he hx ht.generation h.compact C.height hc
    Q hQ R hR T hT

include C in
theorem joint_of_padic (h : W.PadicGeometry A q) :
    ∃ B, IsNormalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer 0 B :=
  C.joint_of_detected (C.detected_of_padic h) (C.walls_of_padic hf hw h)

theorem padic_ordinary (y : w.JacquetLine K' ρ) (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hg : W.PadicGeometry A q)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' 1) (t : C.gallery.target.WindowChange y.right K' w.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w.WhittakerEquation (ρ 0) (W.jointOperator K π A q J) (y.Ω 0) (y.Ωw 0) :=
  (joint_ordinary_iff y C (C.joint_of_padic hf hw hg) h hl he hL s t).mpr (ht.one.trans hs.one.symm)

theorem padic_exceptional {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} (ε : Conjugator D P')
    (y : (ε.residual w₀).JacquetLine K' (fun z => ε.toLift.act (W.twists π A q z)))
    (C : W.UnramifiedGallery K π A q J y.U y.ρ) (hg : W.PadicGeometry A q)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' ε.rep)
    (t : C.gallery.target.WindowChange y.right K' w₀.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.jointOperator K π A q J)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) :=
  (joint_exceptional_iff ε y C (C.joint_of_padic hf hw hg) h hl he hL s t).mpr
    (ht.one.trans hs.one.symm)

end UnramifiedGallery
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
