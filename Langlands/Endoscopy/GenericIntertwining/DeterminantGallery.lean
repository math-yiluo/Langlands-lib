import Langlands.Endoscopy.GenericIntertwining.LeviGallery
import Langlands.Endoscopy.GenericIntertwining.ChamberDetection
import Langlands.Endoscopy.GenericIntertwining.DeterminantExtension

/-! # The joint comparison from common parabolics and matched exponents -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ArthurNormalization

theorem LeviParabolic.HeightData.continuous_height {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M K : Subgroup G} {Q : LeviParabolic M} {ι : Type*}
    {A : M →* Multiplicative (ι → ℤ)} (h : Q.HeightData K A) : Continuous A := by
  let V : OpenSubgroup M := ⟨K.subgroupOf M, h.isOpen.preimage continuous_subtype_val⟩
  have hA : IsOpen (A.ker : Set M) := by
    apply Subgroup.isOpen_of_openSubgroup _ (U := V)
    intro m hm
    have ht := h.trivial ⟨m, Q.split.levi_le m.2⟩ hm
    change A (Q.split.projection ⟨m, Q.split.levi_le m.2⟩) = 1 at ht
    rwa [Q.split.projection_levi] at ht
  let : DiscreteTopology (M ⧸ A.ker) := QuotientGroup.discreteTopology hA
  exact (continuous_of_discreteTopology (f := QuotientGroup.lift A.ker A le_rfl)).comp
    QuotientGroup.continuous_mk

/-- Projection from a common parabolic restricts to the identity on the smaller Levi. -/
theorem ArthurNormalization.CommonProjection.of_parabolic {G : Type*} [Group G] [TopologicalSpace G]
    {T M : Subgroup G} {Q R : LeviParabolic M} (hm : M ≤ T) (E : LeviParabolic T)
    (he : IsClosed (E.P : Set G)) (hp : Continuous E.split.projection)
    (hq : Q.P ≤ E.P) (hr : R.P ≤ E.P) : CommonProjection Q R T := by
  refine ⟨E.P, he, hq, hr, E.split.projection, hp, ?_⟩
  intro m
  exact congrArg Subtype.val (E.split.projection_levi (Subgroup.inclusion hm m))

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

variable [TopologicalSpace k] [IsTopologicalRing k]

/-- The larger parabolic for an adjacent pair and its continuous Levi projection. -/
def CommonParabolics (W : x.WeylWeights w d l k ι η) : Prop :=
  ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    ∀ T, separatingLevis W.std D.M Q R = {T} → ∃ E : LeviParabolic T,
      IsClosed (E.P : Set G) ∧ Continuous E.split.projection ∧ Q.P ≤ E.P ∧ R.P ≤ E.P

/-- Matrix, torus and group hypotheses for the joint comparison. -/
structure MatrixGeometry (W : x.WeylWeights w d l k ι η)
    (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ) : Prop where
  read : Continuous W.frame.read
  torus : ∃ (ϖ : kˣ) (ν : kˣ →* _root_.Multiplicative ℤ) (qF : ℝ) (e : ℕ),
    (ν ϖ).toAdd ≠ 0 ∧ Continuous ν ∧ 1 < qF ∧ q = qF ^ e ∧ e ≠ 0 ∧
    ExponentsMatch W.frame W.L A q qF ϖ W.wt ∧ TorusGeneration W.frame W.L D.M ϖ
  compact : ∀ Q ∈ parabolicsWithLevi W.std D.M, Jacquet.Localization.IsLimitOfCompactSubgroups Q.N
  roots : ∀ T, IsRootLevi W.std D.M T → SplitLevis W.std D.M T W.frame W.L
  common : W.CommonParabolics

namespace UnramifiedGallery
variable [SecondCountableTopology G] (C : W.UnramifiedGallery K π A q J U χ)

local notation "S" => parabolicsWithLevi W.std D.M
local notation "ρ" => W.twists π A q

omit [BorelSpace G] [LocallyCompactSpace D.M] in
include C in
theorem finite_and_geometry (h : W.MatrixGeometry A q) : Set.Finite S ∧ W.LeviGeometry A := by
  obtain ⟨ϖ, ν, qF, e, hv, hc, hf, hq, he, hx, hg⟩ := h.torus
  refine ⟨W.partition.finite_of_splitLevis C.products.distance hv W.faithful h.roots C.chambers,
    hx.1, h.compact, h.roots, ?_⟩
  intro Q hQ R hR T hT
  have hm : T ∈ separatingLevis W.std D.M Q R := hT.symm ▸ Set.mem_singleton T
  obtain ⟨E, hE, hp, h₁, h₂⟩ := h.common Q hQ R hR T hT
  have ht := CommonProjection.of_parabolic hm.1.1.1 E hE hp h₁ h₂
  exact ht.extendsCentral W.faithful h.read hx hq he hf hv hc
    (C.height Q hQ).continuous_height hg (h.compact Q hQ) (h.compact R hR)

include C in
theorem joint_of_matrix (h : W.MatrixGeometry A q) :
    ∃ B, IsNormalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer 0 B := by
  obtain ⟨hS, hg⟩ := C.finite_and_geometry h
  exact C.joint_of_levi hS hg

theorem matrix_ordinary (y : w.JacquetLine K' ρ) (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hg : W.MatrixGeometry A q)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' 1) (t : C.gallery.target.WindowChange y.right K' w.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w.WhittakerEquation (ρ 0) (W.jointOperator K π A q J) (y.Ω 0) (y.Ωw 0) :=
  (joint_ordinary_iff y C (C.joint_of_matrix hg) h hl he hL s t).mpr
    (ht.one.trans hs.one.symm)

theorem matrix_exceptional {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} (ε : Conjugator D P')
    (y : (ε.residual w₀).JacquetLine K' (fun z => ε.toLift.act (W.twists π A q z)))
    (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hg : W.MatrixGeometry A q)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' ε.rep)
    (t : C.gallery.target.WindowChange y.right K' w₀.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.jointOperator K π A q J)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) :=
  (joint_exceptional_iff ε y C (C.joint_of_matrix hg) h hl he hL s t).mpr
    (ht.one.trans hs.one.symm)

end UnramifiedGallery
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
