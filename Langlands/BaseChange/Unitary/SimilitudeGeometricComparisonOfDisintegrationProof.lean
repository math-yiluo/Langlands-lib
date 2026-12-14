import Langlands.BaseChange.Unitary.SimilitudeGeometricComparisonOfDisintegration
import Langlands.BaseChange.Unitary.SimilitudeGeometricVolume
import Langlands.BaseChange.Unitary.SimilitudeGeometricWeightsProof
import Langlands.BaseChange.Unitary.SimilitudeAdelicNormFibreCountProof

/-! # Geometric comparison from the adelic orbital systems -/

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

set_option maxHeartbeats 4600000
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

private theorem weighted_of_system (g : RationalGroupPoints k G)
    (A : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) Measure.haar)
    (ref : TwistedGeometricMeasures Γ₁ (MonoidHom.id X) (rationalNormOne k G g) Measure.haar)
    (href : ref.centralizer = A.centralizer (rationalNormOne k G g))
    {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
    [LocallyCompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Δ : Subgroup Z} {β : Z ≃ₜ* Z} {nu : Measure Z} {f : Z → ℂ} {p : Z → Prop}
    (hΔ : IsDiscrete (Δ : Set Z))
    (r : ContributingTwistedClasses Δ β.toMonoidHom f)
    (N : SimilitudeLocalOrbitalMeasures β.toMonoidHom nu)
    (m : ∀ z, TwistedGeometricMeasures Δ β z nu) (hm : ∀ z, (m z).centralizer = N.centralizer z)
    (a : SimilitudeStableOrbitalSum β.toMonoidHom nu f p) (ha : a.measures = N)
    (ht : SimilitudeOrbitalTransport Γ₁ Δ A N (rationalNormOne k G g) p)
    {rel : Z → Z → Prop} {w : ℝ≥0∞ → ℂ} (hw : SimilitudeFibreWeight Δ β.toMonoidHom p rel w)
    (hc : ∀ y z : Z, p y → p z → rel y z → N.value f y = N.value f z) :
    SimilitudeWeightedGeometricFibre D g ref.centralizer (ref.rational Set.univ)
      (w (ref.rational Set.univ)) r (fun i => m (r.representative i)) a := by
  subst N
  refine weightedGeometricFibre_of_transport D g ref r _ a β.continuous hΔ hw hc ?_ ?_
  · intro y hy
    obtain ⟨e, he, _⟩ := ht y hy
    exact ⟨e, href.symm ▸ he⟩
  · intro i hi
    obtain ⟨e, he, hr⟩ := ht _ hi
    refine ⟨⟨e, ?_, hr (r.representative i).property⟩, hm _⟩
    rw [href, hm]
    exact he

private theorem exists_geometric_equiv {Z : Type} [Group Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {Δ : Subgroup Z} {nu : Measure Z} (β : Z ≃ₜ* Z)
    (N : SimilitudeLocalOrbitalMeasures β.toMonoidHom nu) (hΔ : IsDiscrete (Δ : Set Z))
    (z : Z) : ∃ d : TwistedGeometricMeasures Δ β z nu, d.centralizer = N.centralizer z :=
  exists_geometricMeasures_of_orbital N β.continuous hΔ z

set_option maxHeartbeats 3000000 in
/-- The arithmetic and volume argument applied to the two orbital systems. -/
theorem similitudeGeometricComparisonOfDisintegration :
    SimilitudeGeometricComparisonOfDisintegration D := by
  intro h d d' S U W f φ away t c hd hc fOne φOne r r'
  have hs := h d d' S U W f φ away t c hd hc
  let A := hs.choose
  let N := hs.choose_spec.choose
  have hsys := hs.choose_spec.choose_spec
  have hΓ := isDiscrete_rationalNormOneSubgroup k G
  have hΓ' := isDiscrete_rationalNormOneSubgroup k H
  have em := exists_geometricMeasures_of_orbital A continuous_id hΓ
  let m := fun x => (em x).choose
  have hm := fun x => (em x).choose_spec
  have en := exists_geometric_equiv (Z := Y) (normOneAut k τ) N hΓ'
  let m' := fun x => (en x).choose
  have hm' := fun x => (en x).choose_spec
  refine Exists.intro (fun i => m (r.representative i)) ?_
  with_reducible refine Exists.intro (fun i => m' (r'.representative i)) ?_
  intro g hg
  have hcount := (similitudeAdelicNormFibreCount D).2 g hg
  let q := hcount.choose
  have hq := hcount.choose_spec
  have w := similitudeGeometricWeights D g q hq
  let a := (hsys g hg).choose
  let b := (hsys g hg).choose_spec.choose
  have hab := (hsys g hg).choose_spec.choose_spec
  have htr := hab.2.2
  have hcst := htr.2.2
  let ref := m (rationalNormOne k G g)
  have hv := reference_volume_pos_finite k G iG d g ref
  refine ⟨q, ref, a, ?_⟩
  with_reducible refine ⟨b, ?_⟩
  intro V
  refine ⟨hq, hv.1, hv.2, ?_, ?_, hcst.2⟩
  ·
    exact weighted_of_system (β := ContinuousMulEquiv.refl X) D g A ref (hm _) hΓ r.toContributingTwistedClasses
      A m hm a hab.1 htr.1 w.1 (fun _ _ _ _ hfalse => hfalse.elim)
  ·
    with_reducible
      have hu := weighted_of_system (Z := Y) (β := normOneAut k τ) D g A ref (hm _) hΓ' r'.toContributingTwistedClasses
        N m' hm' b hab.2.1 htr.2.1 w.2 (fun y z hy hz hrel => hcst.1 y z hy hz hrel.2.2)
    exact hu

end Langlands.BaseChange.Unitary
