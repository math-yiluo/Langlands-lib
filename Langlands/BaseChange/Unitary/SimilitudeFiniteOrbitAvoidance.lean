import Langlands.BaseChange.Unitary.SimilitudeBoundedPatch
import Langlands.BaseChange.Unitary.SimilitudeFinitePlacePatches
import Langlands.BaseChange.Unitary.SimilitudeStabilizingBumpsProof
import Langlands.BaseChange.Unitary.SimilitudeLocalFibreSums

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

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (v : Langlands.Global.FinitePlace k)
  (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "Pv" => placeCompletion k (Sum.inr v)
local notation "liftv" => geometricPointMap (k := k) (F := Fv)
local notation "stable" => SimilitudeStablyConjugate (G := G) (F := Fv)
private local instance : NontriviallyNormedField Fv := FiniteCompletion.unramifiedBaseNormedField v
private local instance : @CompleteSpace Fv (FiniteCompletion.unramifiedBaseNormedField v).toUniformSpace :=
  FiniteCompletion.unramifiedBase_complete v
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

open private SimilitudePatchValues.at_regular from
  Langlands.BaseChange.Unitary.SimilitudeStabilizingBumpsProof
open private sum_values_eq from Langlands.BaseChange.Unitary.SimilitudeLocalFibreSums

private local instance : SecondCountableTopology Pv := finiteCompletion_secondCountableTopology k v
private local instance : SecondCountableTopology Gv := (G).affinePointsSecondCountableTopology Pv
private local instance : TotallyDisconnectedSpace Gv :=
  placeGroupPoints_totallyDisconnectedSpace k G v
local notation "Hv" => PlaceGroupPoints k W (Sum.inr v)
private local instance : SecondCountableTopology Hv := (W).affinePointsSecondCountableTopology Pv
private local instance : TotallyDisconnectedSpace Hv :=
  placeGroupPoints_totallyDisconnectedSpace k W v

local notation "τ[" σ "]" => unitGaloisAut k L G σ
local notation "θ[" σ "]" => GroupScheme.affinePointsTarget W (τ[σ]).asIso.hom Pv

/-- Among the specified points, only points of the central fibre can have
their twisted orbit meet the support of the test. -/
def SimilitudeFiniteOrbitAvoidance {X : Type} [Group X] [TopologicalSpace X]
    (θ : X →* X) (T : Set X) (q : X → Prop) (f : X → ℂ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ tsupport f, IsTwistedConjugate ⊤ θ x y → q x

/-- The compact bounds for the stabilizing tests can be chosen before the
finite sets of ordinary and twisted classes to be separated. -/
theorem exists_similitudeAvoidingPair (hi : IsCentral i)
    (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    {g : Gv} {u : Hv} (hg : IsSimilitudeRegularAt i v true g)
    (hu : IsSimilitudeStableNorm J τ[σ] d g u)
    {mu : Measure Gv} {nu : Measure Hv}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) mu)
    (m' : SimilitudeLocalOrbitalMeasures θ[σ] nu)
    (hm : m.Normalized) (hm' : m'.Normalized)
    (htr : ∀ x : Gv, IsSimilitudeRegularAt i v false x →
      (∀ y, stable x y → SimilitudeOrdinaryMeasureTransport v m x y) ∧
      (∀ z, IsSimilitudeStableNorm J τ[σ] d x z → SimilitudeNormMeasureTransport J τ[σ] d v m m' x z)) :
    ∃ (B : Set Gv) (B' : Set Hv), IsCompact B ∧ IsCompact B' ∧
      ∀ (T : Set Gv) (T' : Set Hv), T.Finite → T'.Finite →
      ∃ (f : SchwartzBruhat Gv) (φ : SchwartzBruhat Hv),
        tsupport f ⊆ B ∧ tsupport φ ⊆ B' ∧
        SimilitudeFiniteOrbitAvoidance (MonoidHom.id Gv) T (stable g) f ∧
        SimilitudeFiniteOrbitAvoidance θ[σ] T' (IsSimilitudeStableNorm J τ[σ] d g) φ ∧
        SimilitudeRegularEllipticCutoff i J τ[σ] d v f φ ∧
        SimilitudeLocalTestsMatch i J τ[σ] d v m m' true f φ ∧
        ∀ r : SimilitudeFibreRepresentatives (MonoidHom.id Gv) (stable g),
          (∑ j, m.value f (r.point j)) = 1 := by
  classical
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  let : LocallyCompactSpace (twistedCentralizer (MonoidHom.id Gv) g) :=
    (isClosed_twistedCentralizer (MonoidHom.id Gv) continuous_id g).locallyCompactSpace
  have hrefl (x : Gv) : stable x x := IsTwistedConjugate.refl _ _ _
  have hl := largestCompact_of_isSimilitudeRegularAt i v hg
  obtain ⟨A, ho⟩ := exists_similitudePatchWindowAt v i d hσ.pos hg
  obtain ⟨a⟩ := nonempty_similitudeOrdinaryRepresentativesAt hg
  obtain ⟨b⟩ := nonempty_similitudeTwistedRepresentativesAt hσ hg
  obtain ⟨p⟩ := nonempty_similitudeOrdinaryPatchAt v i hg a
  obtain ⟨p'⟩ := nonempty_similitudeTwistedPatchAt v i σ d hσ hg b
  have hθ : Continuous θ[σ] := (W).continuous_affinePointsTarget Pv (τ[σ]).asIso.hom
  obtain ⟨K, h1, hko, hkc, _⟩ := Langlands.Topology.hasCompactOpenNeighborhoodBasis_of_mathlib
    (1 : Gv) Set.univ univ_mem
  obtain ⟨K', h1', hko', hkc', _⟩ := Langlands.Topology.hasCompactOpenNeighborhoodBasis_of_mathlib
    (1 : Hv) Set.univ univ_mem
  have hs := similitudeOrdinaryFibreRelation (G := G) (F := Fv)
  have hq := similitudeTwistedFibreRelation (G := G) (F := Fv) σ d hσ
  refine ⟨_, _, p.compact_bound (S := Gv) (X := Gv) continuous_id hkc (A.ordinary (S := Gv) ho).compact,
    p'.compact_bound (S := Gv) (X := Hv) hθ hkc' A.compact, ?_⟩
  intro T T' ht ht'
  obtain ⟨C, hsub, hc, hT, hT'⟩ := A.shrink (S := Gv) (X := Hv)
    (similitudePowerOpen_centralizer (G := G) (F := Fv) g d hσ.pos) hs hq ht ht'
  obtain ⟨f, hB, hf, hv⟩ := p.boundedTest (S := Gv) (X := Gv) hs hm continuous_id hl ⟨g, hrefl g⟩
    (C.ordinary (S := Gv) hc) hkc hko ⟨1, h1⟩ (similitudeOrdinaryConjugationOpenAt v i)
  obtain ⟨φ, hB', hφ, hw⟩ := p'.boundedTest (S := Gv) (X := Hv) hq hm' hθ hl ⟨u, hu⟩ C hkc' hko' ⟨1, h1'⟩
    (similitudeTwistedConjugationOpenAt v i σ d hσ)
  rw [C.region (S := Gv) hc] at hv
  refine ⟨f, φ, hB.trans (p.bound_mono (S := Gv) (X := Gv) K (Set.image_mono hsub)),
    hB'.trans (p'.bound_mono (S := Gv) (X := Hv) K' hsub), ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy he
    obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hf y hy
    rw [pow_one] at hzy
    exact hT z hz x hx (hs.invariant hzy he.symm)
  · intro x hx y hy he
    obtain ⟨z, hz, hzy⟩ := hφ y hy
    exact hT' z hz x hx (hq.invariant hzy he.symm)
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hf x hx
    exact ((C.ordinary (S := Gv) hc).regular z hz).of_stablyConjugate hi hzx
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hφ x hx
    exact ⟨_, C.regular z hz, hzx⟩
  · intro x hx
    obtain ⟨h₁, h₂⟩ := htr x hx
    obtain ⟨r, hr, hc⟩ := SimilitudePatchValues.at_regular (S := Gv) (X := Gv) hv x
      (nonempty_similitudeOrdinaryRepresentativesAt hx)
    obtain ⟨r', hr', hc'⟩ := SimilitudePatchValues.at_regular (S := Gv) (X := Hv) hw x
      (nonempty_similitudeTwistedRepresentativesAt hσ hx)
    exact ⟨h₁, h₂, r, r', fun _ => hr.trans hr'.symm,
      fun _ => ⟨fun y hy => hc y x hy (hrefl x), hc'⟩⟩
  · intro r
    have hmem : g ∈ similitudePatchRegion stable g d C.V := by
      refine ⟨1, C.one, ?_⟩
      rw [Subgroup.coe_one, one_pow, one_mul]
      exact hrefl g
    obtain ⟨r', hs, c, _, hc⟩ := hv.inside g hmem
    exact (sum_values_eq r r' (m.value f) fun x y hx hy _ =>
      (hc x hx).trans (hc y hy).symm).trans hs

end Langlands.BaseChange.Unitary
