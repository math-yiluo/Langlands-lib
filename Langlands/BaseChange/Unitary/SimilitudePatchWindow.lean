import Langlands.BaseChange.Unitary.SimilitudeConjugationOpen
import Langlands.BaseChange.Unitary.SimilitudeRegularSection
import Langlands.GroupScheme.AffinePointTotallyDisconnected
import Langlands.Topology.LocallyProfinite
import Langlands.Global.FiniteCompletionUnramified

/-! # A common neighbourhood for ordinary and twisted norm sections -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open Langlands.GroupScheme Langlands.TraceFormula Langlands.HarmonicAnalysis
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

section Group

variable {S X : Type} [Group S] [Group X] [TopologicalSpace S] [TopologicalSpace X]
  {s : S → S → Prop} {R : S → Prop} {g : S} {d : ℕ}
local notation "C" => twistedCentralizer (MonoidHom.id S) g

/-- Compact open parameters for a regular section separated by stable classes. -/
structure SimilitudePatchWindow (s : S → S → Prop) (R : S → Prop) (g : S) (d : ℕ) where
  V : Set (twistedCentralizer (MonoidHom.id S) g)
  one : 1 ∈ V
  compact : IsCompact V
  isOpen : IsOpen V
  regular : ∀ a ∈ V, R (a.val ^ d * g)
  separate : ∀ a ∈ V, ∀ b ∈ V, s (a.val ^ d * g) (b.val ^ d * g) → a = b

variable (A : SimilitudePatchWindow s R g d)

def SimilitudePatchWindow.ordinary [IsTopologicalGroup S]
    (ho : IsOpen ((fun a => a ^ d) '' A.V)) : SimilitudePatchWindow s R g 1 where
  V := (fun a => a ^ d) '' A.V
  one := ⟨1, A.one, one_pow _⟩
  compact := A.compact.image (continuous_id.pow d)
  isOpen := ho
  regular := by
    rintro _ ⟨a, ha, rfl⟩
    rw [pow_one]
    exact A.regular a ha
  separate := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [pow_one, pow_one] at h
    exact congrArg (· ^ d) (A.separate a ha b hb h)

theorem SimilitudePatchWindow.region [IsTopologicalGroup S]
    (ho : IsOpen ((fun a => a ^ d) '' A.V)) :
    similitudePatchRegion s g 1 (A.ordinary ho).V = similitudePatchRegion s g d A.V := by
  ext h
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, he⟩
    rw [pow_one] at he
    exact ⟨a, ha, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a ^ d, ⟨a, ha, rfl⟩, by rw [pow_one]; exact he⟩

variable [IsTopologicalGroup S] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
  {θ : X →* X} {q : S → X → Prop} {mu : Measure X} {m : SimilitudeLocalOrbitalMeasures θ mu}

open Langlands.QuotientIntegration in
theorem SimilitudePatchWindow.test (hp : SimilitudeFibreRelation θ s q)
    (hm : m.Normalized) (hθ : Continuous θ) (hl : HasLargestCompactOpenSubgroup C)
    (hr : ∃ x, q g x) {r : SimilitudeFibreRepresentatives θ (q g)}
    (patch : SimilitudeFibrePatch θ d q R g r)
    (hopen : ∀ h, R h → ∀ x, q h x → SimilitudeConjugationOpen θ x) :
    ∃ f : SchwartzBruhat X, (∀ x ∈ tsupport f, ∃ h, R h ∧ q h x) ∧
      SimilitudePatchValues m q (similitudePatchRegion s g d A.V) f := by
  obtain ⟨K, h1, ho, hc, _⟩ := Langlands.Topology.hasCompactOpenNeighborhoodBasis_of_mathlib
    (1 : X) Set.univ univ_mem
  exact exists_similitudePatchTest patch hp hm hθ hl hr A.compact ⟨1, A.one⟩ A.regular
    A.separate hc ho ⟨1, h1⟩ (patch.isOpen_box A.isOpen A.regular ho hopen)

end Group

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (v : Langlands.Global.FinitePlace k)
  (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "Pv" => placeCompletion k (Sum.inr v)
local notation "stable" => SimilitudeStablyConjugate (G := G) (F := Fv)
local notation "reg" => IsSimilitudeRegularAt i v true
private local instance : NontriviallyNormedField Fv := FiniteCompletion.unramifiedBaseNormedField v
private local instance : @CompleteSpace Fv (FiniteCompletion.unramifiedBaseNormedField v).toUniformSpace :=
  FiniteCompletion.unramifiedBase_complete v

/-- Shrink the ordinary section and the power chart simultaneously. -/
theorem exists_similitudePatchWindowAt (d : ℕ) (hd : 0 < d) {g : Gv} (hg : reg g) :
    ∃ A : SimilitudePatchWindow stable reg g d, IsOpen ((fun a => a ^ d) '' A.V) := by
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  let : TotallyDisconnectedSpace Gv := placeGroupPoints_totallyDisconnectedSpace k G v
  let C := twistedCentralizer (MonoidHom.id Gv) g
  let : LocallyCompactSpace C :=
    (isClosed_twistedCentralizer (MonoidHom.id Gv) continuous_id g).locallyCompactSpace
  obtain ⟨U, hu, hr, hs⟩ := exists_similitudeRegularSectionAt v i hg
  obtain ⟨W, hw, h1, hinj, hopen⟩ := similitudePowerOpen_centralizer (G := G) (F := Fv) g d hd
  let f (a : C) := a.val ^ d * g
  have hf : Continuous f := (continuous_subtype_val.pow d).mul continuous_const
  have hf1 : f 1 = g := by simp [f]
  obtain ⟨V, hV, ho, hc, hv⟩ := Langlands.Topology.hasCompactOpenNeighborhoodBasis_of_mathlib
    (1 : C) (W ∩ f ⁻¹' U) (inter_mem (hw.mem_nhds h1) (hf.continuousAt (by rwa [hf1])))
  have hcomm (a : C) : Commute (f a) g := by
    have ha : a.val ∈ twistedCentralizer (MonoidHom.id Gv) g := a.property
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at ha
    exact (Commute.pow_left (show Commute a.val g from ha) d).mul_left (Commute.refl _)
  refine ⟨⟨V, hV, hc, ho, fun a ha => (hr _ (hv ha).2 (hcomm a)).1, ?_⟩,
    hopen V (fun _ ha => (hv ha).1) ho⟩
  rintro a ha b hb ⟨c, _, he⟩
  apply hinj (hv ha).1 (hv hb).1
  apply Subtype.ext
  suffices heq : f a = f b from mul_right_cancel heq
  apply (hs (f a) (hv ha).2 (hcomm a) (f b) (hv hb).2 (hcomm b) c ?_).1
  rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
  exact he

theorem similitudeOrdinaryConjugationOpenAt (g : Gv) (hg : reg g) (x : Gv) (hx : stable g x) :
    SimilitudeConjugationOpen (MonoidHom.id Gv) x := by
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  obtain ⟨_, _, _, ht, _⟩ := hg
  have hr := similitudeRigidPoint_of_stable ht hx
  have h := similitudeConjugationOpen_of_rigid (F := Fv) (Iso.refl G) x
  simp only [Iso.refl_hom, affinePointsTarget_identity, MonoidHom.comp_id] at h
  exact h hr

variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
local notation "W" => weilGroup k L G
local notation "J" => AffineWeil.unit k L G
private local instance : IsAffine (W).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (W).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X

theorem similitudeTwistedConjugationOpenAt (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    (g : Gv) (hg : reg g) (u : PlaceGroupPoints k W (Sum.inr v))
    (hu : IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g u) :
    SimilitudeConjugationOpen (GroupScheme.affinePointsTarget W
      (unitGaloisAut k L G σ).asIso.hom Pv) u := by
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  obtain ⟨_, _, _, ht, _⟩ := hg
  apply similitudeConjugationOpen_of_rigid (F := Fv) (unitGaloisAut k L G σ).asIso u
  refine similitudeRigidAction_twisted _ d hσ.pos ?_ _ (similitudeRigidPoint_of_norm ht hu)
  intro x
  rw [unitGaloisAut_hom, unitGalois_iterate, hσ.pow_eq_one, unitGaloisAction_one,
    affinePointsTarget_identity]
  rfl

end Langlands.BaseChange.Unitary
