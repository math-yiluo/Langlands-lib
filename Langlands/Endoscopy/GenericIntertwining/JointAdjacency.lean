import Langlands.Endoscopy.GenericIntertwining.AdjacentSpecialization
import Langlands.Endoscopy.GenericIntertwining.JointGallery
import Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison

/-! # The joint comparison reduced to adjacent regularity -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining

section Ambient
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {P Q R : LeviParabolic M} {S : Set (LeviParabolic M)}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {γ : ℂ → Λ} {J : ∀ s, SameLeviFamily M (π s)}
    {d : LeviParabolic M → LeviParabolic M → ℕ}

/-- Apply the full identity principle on constant curves through the common
regular points. The two ambient denominators give an open dense domain. -/
theorem LeviParabolic.AlongCurve.generic_eq
    {A B : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    (ha : P.AlongCurve Q K π γ A) (hb : P.AlongCurve Q K π γ B)
    (hf : P.HasFlatExtensions K π) (hi : ∀ g : G, ∃ (p : Q.P) (k : K), g = p.val * k.val)
    {t : Λ} (ho : ∀ᶠ s in 𝓝 t, ∀ f, A s f = B s f) (u : Λ) :
    ∀ᶠ s in regularFilter u, ∀ f, A s f = B s f := by
  obtain ⟨a, ha, ha₀, he⟩ := ha
  obtain ⟨b, hb, hb₀, he'⟩ := hb
  obtain ⟨x, hx⟩ := ha₀.exists
  obtain ⟨y, hy⟩ := hb₀.exists
  obtain ⟨hop, hd⟩ := isOpen_dense_ne_zero ha ⟨γ x, hx⟩ hb ⟨γ y, hy⟩
  filter_upwards [regularFilter.of_dense (t := u) hop hd] with s hs
  have h₁ : P.AlongCurve Q K π (fun _ => s) A := ⟨a, ha, Eventually.of_forall fun _ => hs.1, he⟩
  have h₂ : P.AlongCurve Q K π (fun _ => s) B := ⟨b, hb, Eventually.of_forall fun _ => hs.2, he'⟩
  obtain ⟨_, h⟩ := (h₁.agree h₂ hf hi (t := t) (ho.mono fun _ h => subset_closure h)).exists
  exact h

namespace SameLeviFamily

/-- Only length-decreasing splits are needed for existence. -/
theorem CurveEntries.joint_of_adjacent (c : CurveEntries K S π γ J) (hS : S.Finite)
    (h : LocalProducts S d π J) {t : Λ} {r : Λ → LeviParabolic M → LeviParabolic M → ℂ}
    (hr₀ : ∀ P ∈ S, ∀ s, r s P P = 1)
    (hr : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q = 1 → d P R = d Q R + 1 →
      ∀ s, r s P R = r s Q R * r s P Q)
    (ha : ∀ P ∈ S, ∀ Q ∈ S, d P Q = 1 → P.RegularEntry Q K π t
      (fun s => (J s).normalize (r s) P Q)) : ∃ B, IsNormalizedValue K S π J r t B := by
  apply (exists_iff_regularEntries hS).mpr
  apply regularEntries_of_adjacent h.distance _ _ hr₀ hr ha
  · intro P hp
    obtain ⟨u, hu⟩ := h.diagonal P hp
    exact (c.entries P hp P hp).generic_eq (LeviParabolic.AlongCurve.identity P K π γ)
      (c.extensions P hp) (c.iwasawa P hp) (t := u) hu t
  · intro P hp Q hq R hr h₁ h₂
    obtain ⟨u, hu⟩ := h.split P hp Q hq R hr (by rw [h₂, h₁, add_comm])
    exact (c.entries P hp R hr).generic_eq ((c.entries Q hq R hr).comp (c.entries P hp Q hq))
      (c.extensions P hp) (c.iwasawa R hr) (t := u) hu t

end SameLeviFamily
end Ambient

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

/-- Joint holomorphic representatives are only required for distance one.
Every ordered edge can use its own dense open part of a neighborhood. -/
def RegularWalls (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : Representation ℂ D.M V) (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ)
    (J : ∀ s, SameLeviFamily D.M (unramifiedTwist π A q s)) : Prop :=
  ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 → Q.RegularEntry R K (unramifiedTwist π A q) 0
      (fun s => (J s).normalize (W.jointNormalizer s) Q R)

namespace UnramifiedGallery
variable [SecondCountableTopology G] (C : W.UnramifiedGallery K π A q J U χ)

local notation "S" => parabolicsWithLevi W.std D.M
local notation "ρ" => W.twists π A q

omit [BorelSpace G] [LocallyCompactSpace D.M] in
include C in
theorem exists_joint_iff (hS : Set.Finite S) :
    (∃ B, IsNormalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer 0 B) ↔
      W.RegularWalls K π A q J := by
  refine ⟨fun h Q hq R hr _ => (exists_iff_regularEntries hS).mp h Q hq R hr, ?_⟩
  intro hw
  apply C.entries.joint_of_adjacent hS C.products _ _ hw
  · intro Q hq s
    rw [jointNormalizer, normalizingFactor_frameWeightData W.partition _ _ _ _ _ hq hq]
    simp
  · intro Q hq R hr T ht h₁ h₂ s
    have hb := W.partition.between C.products.distance hq hr ht h₁ h₂
    unfold jointNormalizer
    rw [normalizingFactor_frameWeightData W.partition _ _ _ _ _ hq ht,
      normalizingFactor_frameWeightData W.partition _ _ _ _ _ hr ht,
      normalizingFactor_frameWeightData W.partition _ _ _ _ _ hq hr]
    exact SignedChamber.product W.faithful (C.chambers Q hq) (C.chambers R hr) (C.chambers T ht) hb _

theorem joint_ordinary (y : w.JacquetLine K' ρ) (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hS : Set.Finite S) (hw : W.RegularWalls K π A q J)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' 1) (t : C.gallery.target.WindowChange y.right K' w.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w.WhittakerEquation (ρ 0) (W.jointOperator K π A q J) (y.Ω 0) (y.Ωw 0) :=
  (joint_ordinary_iff y C ((C.exists_joint_iff hS).mpr hw) h hl he hL s t).mpr
    (ht.one.trans hs.one.symm)

theorem joint_exceptional {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} (ε : Conjugator D P')
    (y : (ε.residual w₀).JacquetLine K' (fun z => ε.toLift.act (W.twists π A q z)))
    (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hS : (parabolicsWithLevi W.std D.M).Finite) (hw : W.RegularWalls K π A q J)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' ε.rep)
    (t : C.gallery.target.WindowChange y.right K' w₀.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.jointOperator K π A q J)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) :=
  (joint_exceptional_iff ε y C ((C.exists_joint_iff hS).mpr hw) h hl he hL s t).mpr
    (ht.one.trans hs.one.symm)

end UnramifiedGallery
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
