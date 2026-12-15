import Langlands.BaseChange.Unitary.SimilitudeFibreOrbitLocalGlobal
import Langlands.BaseChange.Unitary.SimilitudeFibreRationalApproximationProof
import Langlands.BaseChange.Unitary.SimilitudeSplitNormConjugacyProof
import Langlands.BaseChange.Unitary.SimilitudeRationalOrbitClosedProof
import Langlands.TraceFormula.AdelicTwistedOrbitLocalGlobalProof
import Langlands.BaseChange.Unitary.SimilitudeRegularClosedOrbits
import Langlands.BaseChange.Unitary.SimilitudePatchWindow
import Langlands.BaseChange.Unitary.SimilitudeFinitePlacePatches
import Langlands.BaseChange.Unitary.SimilitudeFibreRelation
import Langlands.BaseChange.Unitary.SimilitudeStabilizerVariation
import Langlands.BaseChange.Unitary.SimilitudeTwistedNormOne
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryNormOne

/-! # Closedness and local detection of orbits in the stable fibres -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField Filter Topology
open Langlands.GroupScheme Langlands.TraceFormula Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

private theorem closedOrbit_of_patch {S X : Type} [Group S] [Group X]
    [TopologicalSpace S] [IsTopologicalGroup S] [TopologicalSpace X] [IsTopologicalGroup X]
    {θ : X →* X} {d : ℕ} {p : S → X → Prop} {R : S → Prop} {g : S}
    {s : S → S → Prop} (hp : SimilitudeFibreRelation θ s p)
    {r : SimilitudeFibreRepresentatives θ (p g)} (P : SimilitudeFibrePatch θ d p R g r)
    (A : SimilitudePatchWindow s R g d)
    (ho : ∀ h, R h → ∀ x, p h x → SimilitudeConjugationOpen θ x)
    (hc : IsClosed {x | p g x}) {y : X} (hy : p g y) :
    IsClosed (Set.range fun x => twistedConj θ x y) := by
  refine isClosed_range_twistedConj_of_locally θ y hc (fun x =>
    hp.invariant hy ⟨x, trivial, rfl⟩) ?_
  intro z hz
  obtain ⟨i, hi⟩ := r.covers z hz
  have hb := P.isOpen_box A.isOpen A.regular isOpen_univ ho i
  have hmem : z ∈ twistedBox θ Set.univ (P.sectionSet A.V i) := by
    obtain ⟨u, _, hu⟩ := hi
    refine ⟨r.point i, ⟨1, A.one, ?_⟩, u, trivial, hu⟩
    simp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hb.mem_nhds hmem), self_mem_nhdsWithin] with w hw hwg
  obtain ⟨_, ⟨a, ha, rfl⟩, b, _, hb'⟩ := hw
  have hw' := hp.invariant (P.member a (A.regular a ha) i) ⟨b, trivial, hb'⟩
  have he : a = 1 := A.separate a ha 1 A.one (hp.unique hw' (by simpa using (show p g w from hwg)))
  subst a
  simp only [map_one, Subgroup.coe_one, one_mul] at hb'
  obtain ⟨c, _, hc'⟩ := hi.symm.trans ⟨b, trivial, hb'⟩
  exact ⟨c, hc'⟩

private theorem continuous_norm {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (θ : X →* X) (hθ : Continuous θ) (l : ℕ) : Continuous (similitudeOrderedNorm θ l) := by
  induction l with
  | zero => exact continuous_const (y := 1)
  | succ l ih =>
    simp_rw [show similitudeOrderedNorm θ (l+1) = fun x =>
      similitudeOrderedNorm θ l x * (θ^[l]) x from funext (similitudeOrderedNorm_succ θ l)]
    exact ih.mul (hθ.iterate l)

section Adelic

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}

private theorem place_rational (v : Place k) (g : RationalGroupPoints k G) :
    atPlace k G v (rational k G g) =
      G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k (placeCompletion k v))) g := by
  change ((G.affinePointMap (CommAlgCat.ofHom (adeleProjection k v))).comp
    (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k _)))) g = _
  rw [← affinePointMap_comp]
  congr 2
  apply CommAlgCat.hom_ext
  exact AlgHom.ext (adeleProjection k v).commutes

private theorem place_one (v : Place k) :
    G.affinePointsTarget (1 : Aut G).asIso.hom (placeCompletion k v) = MonoidHom.id _ :=
  affinePointsTarget_identity _

private theorem closedStableNorm {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) (h : SimilitudeTraceNormalization k H i)
    (j : G ⟶ H) (τ : Aut H) (d : ℕ) (g : RationalGroupPoints k G) (v : Langlands.Global.FinitePlace k)
    (hs : ∀ y : PlaceGroupPoints k H (.inr v),
      IsSimilitudeStableNorm j τ d (atPlace k G (.inr v) (rational k G g)) y →
        ∃ c, c⁻¹ * G.affinePointsTarget j _ (atPlace k G (.inr v) (rational k G g)) * c =
          similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v))) d y) :
    IsClosed {y : PlaceGroupPoints k H (.inr v) |
      IsSimilitudeStableNorm j τ d (atPlace k G (.inr v) (rational k G g)) y} := by
  have hc := (similitudeRationalOrbitClosed k H i h 1 (fun _ => adelicAut_one_apply k _)
    (G.affinePointsTarget j _ g)).2 (.inr v)
  have hr : rational k H (G.affinePointsTarget j _ g) = map k G H j (rational k G g) :=
    DFunLike.congr_fun (rational_naturality k G j) g
  rw [place_one, hr, atPlace_map] at hc
  convert hc.preimage (continuous_norm _
    (H.continuous_affinePointsTarget (placeCompletion k (.inr v)) τ.asIso.hom) d) using 1
  ext y
  constructor
  · intro hy
    exact hs y hy
  · rintro ⟨c, hc'⟩
    apply IsTwistedConjugate.symm
    let f := geometricPointMap (k := k) (F := FiniteCompletion k v) H
    refine ⟨f c, trivial, ?_⟩
    have hf := congrArg f hc'
    simp only [twistedConj_apply, MonoidHom.id_apply, map_mul, map_inv] at hf
    exact hf

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]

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

private theorem closed_at_stabilizer (v : Langlands.Global.FinitePlace k)
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    {g : PlaceGroupPoints k G (.inr v)} (hg : IsSimilitudeRegularAt i v true g)
    (r : SimilitudeFibreRepresentatives
      (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom (placeCompletion k (.inr v)))
      (IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g))
    (hc : IsClosed {y : PlaceGroupPoints k W (.inr v) |
      IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g y})
    {y : PlaceGroupPoints k W (.inr v)} (hy : IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g y) :
    IsClosed (Set.range fun x : PlaceGroupPoints k W (.inr v) => twistedConj
      (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom (placeCompletion k (.inr v))) x y) := by
  obtain ⟨P⟩ := nonempty_similitudeTwistedPatchAt v i σ d hσ hg r
  obtain ⟨A, -⟩ := exists_similitudePatchWindowAt v i d hσ.pos hg
  exact closedOrbit_of_patch (S := PlaceGroupPoints k G (.inr v)) (X := PlaceGroupPoints k W (.inr v))
    (similitudeTwistedFibreRelation (G := G) (F := FiniteCompletion k v)
    σ d hσ) P A (similitudeTwistedConjugationOpenAt v i σ d hσ) hc hy

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem orbit_iff_conjugate (τ : Aut G) (x y : AdelicGroupPoints k G) :
    y ∈ TwistedOrbit (adelicAut k τ) x ↔
    IsTwistedConjugate ⊤ (adelicAut k τ).toMonoidHom x y := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, trivial, hc⟩
  · rintro ⟨c, _, hc⟩
    exact ⟨c, hc⟩

omit [LocallyOfFiniteType G.X.hom] in
private theorem orbit_of_rational (τ : Aut G) (r : RationalGroupPoints k G)
    (hr : IsClosed (TwistedOrbit (adelicAut k τ) (rational k G r)))
    (x : AdelicGroupPoints k G) (hx : IsTwistedConjugate ⊤ (adelicAut k τ).toMonoidHom x (rational k G r)) :
    IsClosed (TwistedOrbit (adelicAut k τ) x) ∧
    ∀ y, IsTwistedConjugate ⊤ (adelicAut k τ).toMonoidHom x y ↔
      ∀ v, IsTwistedConjugate ⊤ (G.affinePointsTarget τ.asIso.hom (placeCompletion k v))
        (atPlace k G v x) (atPlace k G v y) := by
  obtain ⟨a, _, ha⟩ := hx.symm
  have h := adelicTwistedOrbitLocalGlobal k G τ (rational k G r) x ∅ hr (by
    intro v _
    refine ⟨atPlace k G v a, trivial, ?_⟩
    exact (atPlace_adelicTwistedConj k G τ v a _).symm.trans (congrArg (atPlace k G v) ha))
  exact ⟨h.2 (by simp), fun y => (orbit_iff_conjugate τ x y).symm.trans (h.1 y)⟩

end Adelic

private theorem isConj_iff_twistedConjugate_id {A : Type} [Group A] {x y : A} :
    IsConj x y ↔ IsTwistedConjugate ⊤ (MonoidHom.id A) x y := by
  rw [_root_.isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c⁻¹, Subgroup.mem_top _, by simpa only [inv_inv, MonoidHom.id_apply] using hc⟩
  · rintro ⟨c, _, hc⟩
    exact ⟨c⁻¹, by simpa only [inv_inv, MonoidHom.id_apply] using hc⟩

private theorem adelic_one_hom {k : Type} [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) :
    (adelicAut k (1 : Aut G)).toMonoidHom = MonoidHom.id _ :=
  MonoidHom.ext (adelicAut_one_apply k)

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open _root_.Algebra
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)
local notation "iG" => scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "v₁" => Sum.inr D.v₁
private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X

private theorem split_closed_at_stabilizer
    {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W} {away : Bool}
    (t : SimilitudeGlobalFiniteMatch D f φ away) (hl : 2 ∣ l)
    {g : RationalGroupPoints k G}
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g))
    {y : Y} (hy : upperFibre[g, y]) :
    IsClosed (Set.range fun x : PlaceGroupPoints k H v₁ => twistedConj
      ((H).affinePointsTarget (τ).asIso.hom (placeCompletion k v₁)) x (atPlace k H v₁ y)) := by
  let : FiniteDimensional k M :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
  let : IsGalois k L := D.cyclic.isGalois
  let : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_orderOf_eq_card D.generator (by
    rw [IsGalois.card_aut_eq_finrank, D.cyclic.2.1, D.cyclic.2.2.2.1])
  have he := D.cmAtStabilizer.nonempty_tensor_embedding D.extensionAtStabilizer hl
  have hs := similitudeSplitNormConjugacy D (FiniteCompletion k D.v₁) he g hg
  have hc := closedStableNorm iH (similitudeRestrictedTraceNormalization D) j τ l g D.v₁ (by
    rw [place_rational]
    exact hs)
  have hr : IsSimilitudeRegularAt iG D.v₁ false (atPlace k G v₁ (rational k G g)) := by
    obtain ⟨e, T, a, ha, -⟩ := hg
    exact ⟨e, T, a, ha, by simp⟩
  obtain ⟨_, _, _, r, _⟩ := t.matching D.v₁ _ hr
  exact closed_at_stabilizer D.v₁ iG D.generator l D.cyclic hg r hc (hy.2 D.v₁)

/-- Rational approximation and the regular local sections at the stabilizer
place suffice for the closedness and local determination of fibre orbits. -/
theorem similitudeFibreOrbitLocalGlobal : SimilitudeFibreOrbitLocalGlobal D := by
  intro S U W f φ away t g hg
  obtain ⟨hbase, hupper⟩ := similitudeFibreRationalApproximation D g hg
  constructor
  · intro x hx
    obtain ⟨r, _, hr⟩ := hbase x hx
    have hc := (similitudeRationalOrbitClosed k G iG (similitudeBaseTraceNormalization D)
      1 (fun _ => adelicAut_one_apply k _) r).1
    have he (a b : X) : IsTwistedConjugate ⊤ (MonoidHom.id X) a b ↔
        IsTwistedConjugate ⊤ (adelicAut k (1 : Aut G)).toMonoidHom a.val b.val := by
      rw [adelic_one_hom, ← isConj_iff_twistedConjugate_id, ← isConj_iff_twistedConjugate_id,
        isConj_normOne_iff D]
    have h := orbit_of_rational 1 r hc x.val ((he _ _).mp hr)
    refine ⟨h.1, fun z => (he x z).trans ((h.2 z.val).trans ?_)⟩
    simp only [place_one]
  · intro y hy
    obtain ⟨r, _, hr, h⟩ := hupper y hy
    have hc := (similitudeRationalOrbitClosed k H iH (similitudeRestrictedTraceNormalization D)
      τ (adelicAut_unitGaloisAut_positivePointMap k L G D.generator (Gm (Spec (CommRingCat.of k))) iG) r).1
    rcases h with h | ⟨_, hl⟩
    · have h' := orbit_of_rational τ r hc y.val ((twistedConjugate_normOne_iff D _ _).mpr h)
      exact ⟨h'.1, fun z => (twistedConjugate_normOne_iff D y z).symm.trans (h'.2 z.val)⟩
    · classical
      have h' := adelicTwistedOrbitLocalGlobal k H τ (rational k H r) y.val {v₁} hc
        (fun v hv => (hr v (by simpa using hv)).symm)
      refine ⟨h'.2 ?_, fun z => (twistedConjugate_normOne_iff D y z).symm.trans
        ((orbit_iff_conjugate τ y.val z.val).symm.trans (h'.1 z.val))⟩
      intro v hv
      obtain rfl := Finset.mem_singleton.mp hv
      exact split_closed_at_stabilizer D t hl hg hy

end Langlands.BaseChange.Unitary
