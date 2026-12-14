import Langlands.BaseChange.Unitary.SimilitudePatchWindow
import Langlands.BaseChange.Unitary.SimilitudeFinitePlacePatches
import Langlands.BaseChange.Unitary.SimilitudeStabilizingBumpsProof
import Langlands.BaseChange.Unitary.SimilitudeLocalFibreSums

/-! # Localizing a regular section in a prescribed neighborhood -/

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

/-- The parameter restriction used to localize both tests at a finite place. -/
def similitudeRegularParameters (elliptic : Bool) (N : Set Gv) : Set Gv :=
  {x | IsSimilitudeRegularAt i v elliptic x ∧ x ∈ N}

variable {elliptic : Bool} {N : Set (PlaceGroupPoints k G (Sum.inr v))}
local notation "reg" => (fun x => x ∈ similitudeRegularParameters v i elliptic N)
private local instance : NontriviallyNormedField Fv := FiniteCompletion.unramifiedBaseNormedField v
private local instance : @CompleteSpace Fv (FiniteCompletion.unramifiedBaseNormedField v).toUniformSpace :=
  FiniteCompletion.unramifiedBase_complete v

/-- The ordinary and twisted sections may be restricted to an arbitrary
neighborhood of a regular parameter, with an optional ellipticity condition. -/
theorem exists_similitudeRegularTestWindow (d : ℕ) (hd : 0 < d) {g : Gv}
    (hg : IsSimilitudeRegularAt i v elliptic g) (hN : N ∈ 𝓝 g) :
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
    (1 : C) (W ∩ f ⁻¹' (U ∩ N)) (inter_mem (hw.mem_nhds h1) (hf.continuousAt (by rw [hf1]; exact inter_mem hu hN)))
  have hcomm (a : C) : Commute (f a) g := by
    have ha : a.val ∈ twistedCentralizer (MonoidHom.id Gv) g := a.property
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at ha
    exact (Commute.pow_left (show Commute a.val g from ha) d).mul_left (Commute.refl _)
  refine ⟨⟨V, hV, hc, ho, fun a ha => ⟨(hr _ (hv ha).2.1 (hcomm a)).1, (hv ha).2.2⟩, ?_⟩,
    hopen V (fun _ ha => (hv ha).1) ho⟩
  rintro a ha b hb ⟨c, _, he⟩
  apply hinj (hv ha).1 (hv hb).1
  apply Subtype.ext
  suffices heq : f a = f b from mul_right_cancel heq
  apply (hs (f a) (hv ha).2.1 (hcomm a) (f b) (hv hb).2.1 (hcomm b) c ?_).1
  rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
  exact he

theorem similitudeOrdinaryConjugationOpenWithin (g : Gv) (hg : reg g) (x : Gv) (hx : stable g x) :
    SimilitudeConjugationOpen (MonoidHom.id Gv) x := by
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  obtain ⟨_, _, _, ht, _⟩ := hg.1
  have hr := similitudeRigidPoint_of_stable ht hx
  have h := similitudeConjugationOpen_of_rigid (F := Fv) (Iso.refl G) x
  simp only [Iso.refl_hom, affinePointsTarget_identity, MonoidHom.comp_id] at h
  exact h hr

omit [LocallyOfFiniteType G.X.hom] in
/-- The ordinary fibre moves along the regular torus with exponent one. -/
theorem nonempty_similitudeOrdinaryPatchWithin {g : Gv} (hg : reg g)
    (r : SimilitudeFibreRepresentatives (MonoidHom.id Gv) (SimilitudeStablyConjugate g)) :
    Nonempty (SimilitudeFibrePatch (MonoidHom.id Gv) 1 SimilitudeStablyConjugate
      (reg) g r) := by
  have hn (u : Gv) : similitudeOrderedNorm (MonoidHom.id Gv) 1 u = u := by
    rw [similitudeOrderedNorm_succ, similitudeOrderedNorm_zero, one_mul]
    rfl
  refine nonempty_similitudeFibrePatch (liftv G) (liftv G) (geometricPointMap_injective G)
    (fun _ => rfl) ?_ ?_ ?_ hg r
  · rintro x u ⟨c, hc⟩
    rw [hn] at hc
    exact ⟨c, Subgroup.mem_top _, hc⟩
  · intro x hx a b ha hb
    obtain ⟨_, _, _, ht, _⟩ := hx.1
    exact commute_of_same_torus ht ha hb
  · intro x hx u hu
    rw [hn]
    exact exists_centralizerEquiv_of_similitudeStablyConjugateAt v i hx.1 hu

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

set_option maxHeartbeats 800000 in
/-- The twisted fibre moves with exponent equal to the period of the cyclic action. -/
theorem nonempty_similitudeTwistedPatchWithin (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    {g : Gv} (hg : reg g)
    (r : SimilitudeFibreRepresentatives
      (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom Pv)
      (IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g)) :
    Nonempty (SimilitudeFibrePatch
      (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom Pv) d
      (IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d)
      (reg) g r) := by
  refine nonempty_similitudeFibrePatch ((liftv W).comp (G.affinePointsTarget J Pv))
    (liftv W) (geometricPointMap_injective W) ?_ ?_ ?_ ?_ hg r
  · intro z
    erw [unitGaloisAut_hom, unitGalois_iterate (G := G) σ Pv d z, hσ.pow_eq_one, unitGaloisAction_one,
      affinePointsTarget_identity]
    rfl
  · rintro x u ⟨c, hc⟩
    exact IsTwistedConjugate.symm ⟨c, Subgroup.mem_top _, hc⟩
  · intro x hx a b ha hb
    obtain ⟨_, _, _, ht, _⟩ := hx.1
    erw [MonoidHom.comp_apply, geometricPointMap_target (F := Fv) J x] at ha hb
    exact commute_geometric_unit_of_torus ht ha hb
  · intro x hx u hu
    exact exists_centralizerEquiv_of_similitudeStableNormAt v i σ d hσ hx.1 hu

theorem similitudeTwistedConjugationOpenWithin (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    (g : Gv) (hg : reg g) (u : PlaceGroupPoints k W (Sum.inr v))
    (hu : IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g u) :
    SimilitudeConjugationOpen (GroupScheme.affinePointsTarget W
      (unitGaloisAut k L G σ).asIso.hom Pv) u := by
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  obtain ⟨_, _, _, ht, _⟩ := hg.1
  apply similitudeConjugationOpen_of_rigid (F := Fv) (unitGaloisAut k L G σ).asIso u
  refine similitudeRigidAction_twisted _ d hσ.pos ?_ _ (similitudeRigidPoint_of_norm ht hu)
  intro x
  rw [unitGaloisAut_hom, unitGalois_iterate, hσ.pow_eq_one, unitGaloisAction_one,
    affinePointsTarget_identity]
  rfl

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

/-- With normalized measures and geometric transport, choose a matched pair
whose supports lie over regular parameters in the prescribed neighborhood.
Its ordinary stable sum at the given norm is one for every representative list. -/
theorem exists_similitudeMatchedPairWithin (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    {g : Gv} {u : Hv} (hg : IsSimilitudeRegularAt i v elliptic g)
    (hu : IsSimilitudeStableNorm J τ[σ] d g u) (hN : N ∈ 𝓝 g)
    {mu : Measure Gv} {nu : Measure Hv}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) mu)
    (m' : SimilitudeLocalOrbitalMeasures θ[σ] nu)
    (hm : m.Normalized) (hm' : m'.Normalized)
    (htr : ∀ x : Gv, IsSimilitudeRegularAt i v false x →
      (∀ y, stable x y → SimilitudeOrdinaryMeasureTransport v m x y) ∧
      (∀ z, IsSimilitudeStableNorm J τ[σ] d x z → SimilitudeNormMeasureTransport J τ[σ] d v m m' x z)) :
    ∃ (f : SchwartzBruhat Gv) (φ : SchwartzBruhat Hv),
      SimilitudeLocalTestsMatch i J τ[σ] d v m m' true f φ ∧
      (∀ x ∈ tsupport f, ∃ y ∈ similitudeRegularParameters v i elliptic N, stable y x) ∧
      (∀ z ∈ tsupport φ, ∃ y ∈ similitudeRegularParameters v i elliptic N,
        IsSimilitudeStableNorm J τ[σ] d y z) ∧
      ∀ r : SimilitudeFibreRepresentatives (MonoidHom.id Gv) (stable g),
        (∑ j, m.value f (r.point j)) = 1 := by
  classical
  have hrefl (x : Gv) : stable x x := IsTwistedConjugate.refl _ _ _
  have hl := largestCompact_of_isSimilitudeRegularAt i v hg
  obtain ⟨A, ho⟩ := exists_similitudeRegularTestWindow v i d hσ.pos hg hN
  obtain ⟨a⟩ := nonempty_similitudeOrdinaryRepresentativesAt hg
  obtain ⟨b⟩ := nonempty_similitudeTwistedRepresentativesAt hσ hg
  have hreg : reg g := ⟨hg, mem_of_mem_nhds hN⟩
  obtain ⟨p⟩ := nonempty_similitudeOrdinaryPatchWithin v i hreg a
  obtain ⟨p'⟩ := nonempty_similitudeTwistedPatchWithin v i σ d hσ hreg b
  have hθ : Continuous θ[σ] := (W).continuous_affinePointsTarget Pv (τ[σ]).asIso.hom
  obtain ⟨f, hf, hv⟩ := (A.ordinary (S := Gv) ho).test (S := Gv) (X := Gv)
    (similitudeOrdinaryFibreRelation (G := G) (F := Fv)) hm continuous_id hl ⟨g, hrefl g⟩ p
      (similitudeOrdinaryConjugationOpenWithin v i)
  obtain ⟨φ, hφ, hw⟩ := A.test (S := Gv) (X := Hv)
    (similitudeTwistedFibreRelation (G := G) (F := Fv) σ d hσ) hm' hθ hl ⟨u, hu⟩ p'
      (similitudeTwistedConjugationOpenWithin v i σ d hσ)
  rw [A.region (S := Gv) ho] at hv
  refine ⟨f, φ, ?_, hf, hφ, ?_⟩
  · intro x hx
    obtain ⟨h₁, h₂⟩ := htr x hx
    obtain ⟨r, hr, hc⟩ := SimilitudePatchValues.at_regular (S := Gv) (X := Gv) hv x
      (nonempty_similitudeOrdinaryRepresentativesAt hx)
    obtain ⟨r', hr', hc'⟩ := SimilitudePatchValues.at_regular (S := Gv) (X := Hv) hw x
      (nonempty_similitudeTwistedRepresentativesAt hσ hx)
    exact ⟨h₁, h₂, r, r', fun _ => hr.trans hr'.symm,
      fun _ => ⟨fun y hy => hc y x hy (hrefl x), hc'⟩⟩
  · intro r
    have hmem : g ∈ similitudePatchRegion stable g d A.V := by
      refine ⟨1, A.one, ?_⟩
      rw [Subgroup.coe_one, one_pow, one_mul]
      exact hrefl g
    obtain ⟨r', hs, c, _, hc⟩ := hv.inside g hmem
    exact (sum_values_eq r r' (m.value f) fun x y hx hy _ =>
      (hc x hx).trans (hc y hy).symm).trans hs

end Langlands.BaseChange.Unitary
