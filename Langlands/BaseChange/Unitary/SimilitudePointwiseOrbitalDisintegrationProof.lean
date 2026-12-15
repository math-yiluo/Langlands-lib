import Langlands.BaseChange.Unitary.SimilitudePointwiseOrbitalDisintegration
import Langlands.BaseChange.Unitary.SimilitudeFibreOrbitalProductProof
import Langlands.BaseChange.Unitary.SimilitudeAdelicOrbitalMeasuresProof
import Langlands.BaseChange.Unitary.SimilitudeAdelicOrbitalInvarianceProof
import Langlands.BaseChange.Unitary.SimilitudeRealOrbitalFactorsProof
import Langlands.BaseChange.Unitary.SimilitudePositiveCentreNormProof
import Langlands.BaseChange.Unitary.SimilitudeFibreOrbitLocalGlobalProof
import Langlands.BaseChange.Unitary.SimilitudeLevelCosetsProof
import Langlands.BaseChange.Unitary.SimilitudeRegularParameter

/-! # Pointwise disintegration of the ordinary and twisted orbital integrals -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "Γ₁" => rationalNormOneSubgroup k G
local notation "Γσ" => rationalNormOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)

open Filter
private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    MeasurableSpace (InfiniteAdelicGroupPoints k J) := borel _

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    BorelSpace (InfiniteAdelicGroupPoints k J) := ⟨rfl⟩

open private orbital_measures from Langlands.BaseChange.Unitary.SimilitudeRealOrbitalFactorsProof
open private adelicAut_positivePointMap positivePointMap_restricted from Langlands.BaseChange.Unitary.SimilitudePositiveCentreNormProof

private theorem level_instances {F : Type} [Field F] [NumberField F]
    {J : GroupScheme (Spec (CommRingCat.of F))} {h : IsAffine J.X.left} {h' : LocallyOfFiniteType J.X.hom}
    {S : Finset (Langlands.Global.FinitePlace F)} (_ : @SimilitudeTensorLevel F _ _ J h h' S) :
    IsAffine J.X.left ∧ LocallyOfFiniteType J.X.hom := ⟨h, h'⟩

private theorem organize {P Q R : Prop} (hr : R) (hp : R → P) (hq : Q) : P ∧ Q ∧ R :=
  ⟨hp hr, hq, hr⟩

set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 4500

/-- Disintegrate over finite places with a common ordinary real normalization,
then compare the two real factors at that normalization. -/
theorem similitudePointwiseOrbitalDisintegration : SimilitudePointwiseOrbitalDisintegration D := by
  intro d d' S U W f φ b t c hd ha fOne φOne
  let := (level_instances W).1
  let := (level_instances W).2
  let := (level_instances U).1
  let := (level_instances U).2
  obtain ⟨A, B', hAB⟩ := similitudeAdelicOrbitalMeasures D d d' t c
  refine ⟨A, B', ?_⟩
  intro g hg x p q V V' L₁ L₂
  obtain ⟨ho, ht⟩ := hAB g hg
  obtain ⟨hord, htw⟩ := similitudeAdelicOrbitalInvariance D t c g hg A B' ho ht
  refine ⟨?_, ?_, hord fOne, ?_⟩
  · intro u hu
    obtain ⟨e, he, hr, _⟩ := ho u hu
    exact ⟨e, he, hr⟩
  · intro y hy
    obtain ⟨e, he, hr, _⟩ := ht y hy
    exact ⟨e, he, hr⟩
  have hx : p x := ⟨fun _ => SimilitudeStablyConjugate.refl _, fun _ => SimilitudeStablyConjugate.refl _⟩
  obtain ⟨mu, hmu, hp⟩ := similitudeFibreOrbitalProduct k G iG d U A t.baseMeasures x (ho x hx)
  obtain ⟨hc, hc'⟩ := similitudeFibreOrbitLocalGlobal D S U W f φ b t g hg
  have htail := (similitudeLevelCosets k G U).2 1 _ (hc x hx).1
  have h1 (v : Place k) : GroupScheme.affinePointsTarget G (1 : Aut G).asIso.hom
      (placeCompletion k v) = MonoidHom.id _ := affinePointsTarget_identity _
  simp only [h1] at htail
  have hbase := hp G iG d U f (MonoidHom.id _) (MonoidHom.id _) (fun _ => MonoidHom.id _)
    (MonoidHom.id _) 1 (MonoidHom.id _) (MonoidHom.id _) (fun _ => MonoidHom.id _)
    continuous_id continuous_id (fun _ => continuous_id) continuous_id (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A t.baseMeasures p ho
    (by
      intro u hu v
      obtain ⟨e, a, he, ha', hm⟩ := (t.matching v _ (isSimilitudeRegularAt_of_rational g iG D.v₁ v hg)).1 _ (hu.2 v)
      refine ⟨e, a, ?_, ha', hm⟩
      have h (w : PlaceGroupPoints k G (.inr v)) : similitudeOrderedNorm (MonoidHom.id _) 1 w = w := by
        simp [similitudeOrderedNorm]
      exact he.trans (congrArg (geometricPointMap (F := FiniteCompletion k v) G)
        (h (atPlace k G (.inr v) u.val)).symm))
    x hx (htail.mono fun _ h => ⟨fun _ hz => hz, h⟩)
  let base := infinite k G x.val
  have hbase' : ∀ᶠ R in atTop, ∀ m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) U.infiniteMeasure,
      m.centralizer base = mu R → SimilitudeOrbitalProduct p x V L₁ R
        (m.value (fun z => ∫ r, f.arch (infinite k G (positivePointMap k G (Gm (Spec (CommRingCat.of k))) iG r) * z)
          ∂similitudeDiagonalHaar k) base) := by
    filter_upwards [hbase] with R hR
    intro m hm
    refine hR m (ContinuousMulEquiv.refl _) 1 ?_ ?_ ?_
    · simp [similitudeOrderedNorm]
    · intro a; simp
    · rw [hm]
      exact Measure.map_id
  refine organize ?_ ?_ ?_
  · intro y hy
    have ht' := (similitudeLevelCosets k H W).2 τ _ (hc' y hy).1
    let realAlg := CommAlgCat.of k (InfiniteAdeleRing k)
    have hu := hp H iH d' W φ (adelicAut k τ).toMonoidHom θ
      (fun v => GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k v))
      (GroupScheme.affinePointsTarget H (τ).asIso.hom realAlg) l (AdelicGroupPoints.map k G H j).toMonoidHom
      (GroupScheme.affinePointsTarget G j realAlg)
      (fun v => GroupScheme.affinePointsTarget G j (placeCompletion k (.inr v)))
      (adelicAut k τ).continuous (normOneAut k τ).continuous
      (fun _ => (H).continuous_affinePointsTarget _ (τ).asIso.hom)
      ((H).continuous_affinePointsTarget _ (τ).asIso.hom)
      (adelicAut_positivePointMap D) (fun a => (positivePointMap_restricted D a).symm)
      (fun _ => rfl) (fun z v => atPlace_map k H (τ).asIso.hom v z) (infinite_map' (τ).asIso.hom)
      (fun z v => atPlace_map k G j (.inr v) z) (infinite_map' j) B' t.twistedMeasures q ht
      (fun z hz v => (t.matching v _ (isSimilitudeRegularAt_of_rational g iG D.v₁ v hg)).2.1 _ (hz.2 v))
      y hy (ht'.mono fun v hv => ⟨fun z hz => by
        change _ ∈ (W.level v).toSubgroup
        rw [← t.generatorLevel v]
        exact ⟨z, hz, rfl⟩, hv⟩)
    filter_upwards [hbase', hu] with R hb hw
    have hrealData := similitudeRealOrbitalFactors D d d' c hd ha g y.val hy
    dsimp only at hrealData
    obtain ⟨m, m', a, e, hn, he, hm, hm', hreal⟩ :=
      @hrealData (mu R) (hmu R)
    refine ⟨m, m', a, e, hn, he, hm', hreal, hb m hm, hw m' e a hn he ?_⟩
    exact (congrArg (Measure.map e) hm.symm).trans hm'
  · intro hpair y z hy hz he
    apply (htw φOne).2 y z hy hz he
    obtain ⟨R, hR, h⟩ := ((eventually_ge_atTop ({D.v₁} : Finset (Langlands.Global.FinitePlace k))).and
      (hpair y hy)).exists
    obtain ⟨_, _, _, _, _, _, _, _, _, hval⟩ := h
    exact ⟨R, _, hR (Finset.mem_singleton_self _), hval⟩
  filter_upwards [hbase'] with R hR
  let := hmu R
  let := U.infiniteHaar
  obtain ⟨m, hm⟩ := orbital_measures c.base.coordinates (MonoidHom.id _) continuous_id
    U.infiniteMeasure base (mu R)
  exact ⟨_, hR m hm⟩

end Langlands.BaseChange.Unitary
