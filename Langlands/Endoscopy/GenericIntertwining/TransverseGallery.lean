import Langlands.Endoscopy.GenericIntertwining.JointAdjacency
import Langlands.Endoscopy.GenericIntertwining.RadicalHeight

/-! # Transverse regularity for an unramified gallery -/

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

namespace UnramifiedGallery
variable [SecondCountableTopology G] (C : W.UnramifiedGallery K π A q J U χ)

local notation "S" => parabolicsWithLevi W.std D.M
local notation "ρ" => W.twists π A q

/-- On each wall, a coordinate dual to the chosen line through the origin
controls both the source heights on the other radical and all changed exponents. -/
def Transverse : Prop :=
  ∀ Q, ∀ hQ : Q ∈ S, ∀ R ∈ S, chamberDistance W.std D.M Q R = 1 →
    ∃ a : (ι → ℂ) →L[ℂ] ℂ, (∀ z, a (W.twist z) = z) ∧ (C.height Q hQ).RadicalHeight R a ∧
      ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
        ∀ s, blockExponent W.wt β (W.twist (a s)) = blockExponent W.wt β s

set_option maxHeartbeats 1200000 in
theorem Transverse.regularWalls (ht : C.Transverse) (hS : Set.Finite S) :
    W.RegularWalls K π A q J := by
  intro Q hQ R hR hd
  obtain ⟨a, ha, hn, he⟩ := ht Q hQ R hR hd
  obtain ⟨_, μ, hc⟩ := C.integrals
  obtain ⟨u, hu⟩ := hc.based Q hQ
  have hi : ∀ᶠ s in 𝓝 u, Q.IntegralAtOne R (unramifiedTwist π A q s) (μ Q R) (J s Q R) :=
    hu.mono fun _ h => h Q hQ R hR (by rw [hc.distance.self_eq_zero Q hQ, zero_add])
  have hf := hn.localFibres (J := fun s => J s Q R) C.closed C.smooth hi
  refine hf.regularEntry (C.entries.entries Q hQ R hR) C.entries.analytic ha
    (C.entries.iwasawa Q hQ) (C.entries.iwasawa R hR) (C.entries.extensions Q hQ)
    (C.entries.extensions R hR) ((C.height Q hQ).regularTranslations π q)
    ((C.height R hR).regularTranslations π q) (c := fun s => (W.jointNormalizer s Q R)⁻¹)
    ?_ (W.meromorphic_normalizer Q hQ R hR 0).inv ?_
  · intro s
    simp only [jointNormalizer, normalizingFactor_frameWeightData W.partition _ _ _ _ _ hQ hR]
    apply congrArg Inv.inv
    exact Finset.prod_congr rfl fun β hb => by rw [he β hb s]
  · exact (exists_iff_regularEntries hS).mp ⟨_, C.gallery.normalized⟩ Q hQ R hR

theorem transverse_ordinary (y : w.JacquetLine K' ρ) (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hS : Set.Finite S) (htw : C.Transverse)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' 1) (t : C.gallery.target.WindowChange y.right K' w.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w.WhittakerEquation (ρ 0) (W.jointOperator K π A q J) (y.Ω 0) (y.Ωw 0) :=
  (joint_ordinary_iff y C ((C.exists_joint_iff hS).mpr (htw.regularWalls C hS)) h hl he hL s t).mpr
    (ht.one.trans hs.one.symm)

theorem transverse_exceptional {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} (ε : Conjugator D P')
    (y : (ε.residual w₀).JacquetLine K' (fun z => ε.toLift.act (W.twists π A q z)))
    (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hS : (parabolicsWithLevi W.std D.M).Finite) (htw : C.Transverse)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' ε.rep)
    (t : C.gallery.target.WindowChange y.right K' w₀.rep)
    (hs : s.Matches y.ω) (ht : t.Matches y.ωw) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.jointOperator K π A q J)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) :=
  (joint_exceptional_iff ε y C ((C.exists_joint_iff hS).mpr (htw.regularWalls C hS)) h hl he hL s t).mpr
    (ht.one.trans hs.one.symm)

end UnramifiedGallery
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
