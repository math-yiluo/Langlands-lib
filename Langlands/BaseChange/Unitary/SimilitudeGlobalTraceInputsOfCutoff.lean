import Langlands.Analysis.TraceClassIdealProof
import Langlands.BaseChange.Unitary.SimilitudeCompactTraceExpansion
import Langlands.BaseChange.Unitary.SimilitudeGlobalTraceInputsOfCutoffStatement
import Langlands.BaseChange.Unitary.SimilitudeTensorConvolutions
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.HomScheme.KernelCorrection
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.TraceFormula.PositiveAverageOrbitSupport
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Cutoff support and the compact similitude trace expansions -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Opposite Topology
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

section TensorSupport

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}

private theorem atFinite_ne_zero_of_global_ne_zero
    (f : SimilitudeTensorTest k G U) {v : Langlands.Global.FinitePlace k} (hv : v ∈ S)
    {x : AdelicGroupPoints k G} (hx : f.global x ≠ 0) :
    f.atFinite v (atPlace k G (.inr v) x) ≠ 0 := by
  classical
  intro h
  have hprod : (∏ w ∈ S, f.atFinite w (atPlace k G (.inr w) x)) = 0 :=
    Finset.prod_eq_zero hv h
  apply hx
  rw [f.tensor]
  simp [Set.indicator, hprod]

private theorem atFinite_ne_zero_of_average_ne_zero
    {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} (d : SimilitudeTraceNormalization k G i)
    (f : SimilitudeTensorTest k G U) {v : Langlands.Global.FinitePlace k} (hv : v ∈ S)
    {x : normOneSubgroup k G} (hx : similitudeCentralAverage k G i d f.global x ≠ 0) :
    f.atFinite v (atPlace k G (.inr v) x) ≠ 0 := by
  let T := Gm (Spec (CommRingCat.of k))
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let := d.finiteIndex
  let ρ := normalizedPositiveHaarMeasure k G T i d.injective PUnit e d.central
  change (∫ a, f.global (positivePointMap k G T i a * (x : AdelicGroupPoints k G)) ∂ρ) ≠ 0 at hx
  obtain ⟨a, ha⟩ := exists_ne_zero_of_integral_ne_zero hx
  have hT : IsSplitTorus T.toGrp := ⟨PUnit, inferInstance, ⟨e⟩⟩
  have hlocal := atFinite_ne_zero_of_global_ne_zero f hv ha
  rwa [atPlace_positivePointMap_mul k G T i hT v a] at hlocal

end TensorSupport

section Regularity

private theorem isSimilitudeRegular_conj
    {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {i : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (hi : IsCentral i)
    {elliptic : Bool} (x y : G.affinePoints (CommAlgCat.of F F))
    (hx : IsSimilitudeRegular i elliptic x) :
    IsSimilitudeRegular i elliptic (y * x * y⁻¹) := by
  obtain ⟨T, t, ⟨hT, ht, hRange⟩, hElliptic⟩ := hx
  let Y := HomScheme.basePointOfAffine G y
  let e := G.innerIso Y
  refine ⟨T, t ≫ e.hom, ⟨hT, ht.comp_iso e, ?_⟩, ?_⟩
  · intro A
    let b := G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) y
    let a := G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) x
    have hact (z : GroupScheme.affinePoints T.toGrp A) :
        GroupScheme.affinePointsTarget T.toGrp (t ≫ e.hom) A z =
          b * GroupScheme.affinePointsTarget T.toGrp t A z * b⁻¹ := by
      rw [affinePointsTarget_apply, Grp.comp_hom_hom, ← Category.assoc, G.comp_innerIso_hom]
      rw [HomScheme.constantPoint_basePointOfAffine]
      rfl
    have hconj (z : G.affinePoints A) :
        b * z * b⁻¹ ∈ twistedCentralizer (MonoidHom.id _) (b * a * b⁻¹) ↔
          z ∈ twistedCentralizer (MonoidHom.id _) a := by
      simpa only [twistedConj_apply, MonoidHom.id_apply, inv_inv] using
        conj_mem_twistedCentralizer_iff (MonoidHom.id _) b⁻¹ a z
    rw [map_mul, map_mul, map_inv]
    ext z
    change (∃ w, GroupScheme.affinePointsTarget T.toGrp (t ≫ e.hom) A w = z) ↔
      z ∈ twistedCentralizer (MonoidHom.id _) (b * a * b⁻¹)
    constructor
    · rintro ⟨w, rfl⟩
      rw [hact, hconj, ← hRange A]
      exact ⟨w, rfl⟩
    · intro hz
      have h := (hconj (b⁻¹ * z * b)).mp (by
        rwa [show b * (b⁻¹ * z * b) * b⁻¹ = z by group])
      change b⁻¹ * z * b ∈ twistedCentralizer (MonoidHom.id _)
        (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) x) at h
      rw [← hRange A] at h
      obtain ⟨w, hw⟩ := h
      exact ⟨w, by rw [hact, hw]; group⟩
  · intro h
    obtain ⟨c, hc, hsplit⟩ := hElliptic h
    exact ⟨c, by rw [← Category.assoc, hc]; exact hi.comp_innerIso_hom Y, hsplit⟩

private theorem isSimilitudeRegularAt_conj
    {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} (hi : IsCentral i)
    (v : Langlands.Global.FinitePlace k) {elliptic : Bool} (x y : PlaceGroupPoints k G (.inr v))
    (hx : IsSimilitudeRegularAt i v elliptic x) :
    IsSimilitudeRegularAt i v elliptic (y * x * y⁻¹) := by
  obtain ⟨e, he⟩ := hx
  refine ⟨e, ?_⟩
  let F := FiniteCompletion k v
  let s := Spec.algebraMap k F
  let b := affinePointsBaseChangeMulEquiv k F F G
  let x' : G.affinePoints (CommAlgCat.of k F) := x
  let y' : G.affinePoints (CommAlgCat.of k F) := y
  change IsSimilitudeRegular (e.hom ≫ (GroupScheme.baseChange s).map i) elliptic
    (b (y' * x' * y'⁻¹))
  rw [map_mul, map_mul, map_inv]
  exact isSimilitudeRegular_conj ((hi.baseChange s).comp e.hom) (b x') (b y') he

end Regularity

section Norm

private theorem affinePointsTarget_aut_pow {k : Type} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (A : CommAlgCat (CommRingCat.of k))
    (τ : Aut G) (m : ℕ) (u : G.affinePoints A) :
    ((G.affinePointsTarget τ.asIso.hom A)^[m]) u =
      G.affinePointsTarget (τ ^ m).asIso.hom A u := by
  induction m with
  | zero =>
    change u = G.affinePointsTarget (𝟙 G) A u
    simp [affinePointsTarget_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Aut.mul_asIso]
    simp only [affinePointsTarget_apply, Iso.trans_hom, Grp.comp_hom_hom, Category.assoc]

private theorem similitudeOrderedNorm_twistedConj {X : Type} [Group X]
    (θ : X →* X) (m : ℕ) (y x : X) :
    similitudeOrderedNorm θ m (y⁻¹ * x * θ y) =
      y⁻¹ * similitudeOrderedNorm θ m x * (θ^[m]) y := by
  have hsucc (d : ℕ) (z : X) :
      similitudeOrderedNorm θ (d + 1) z = similitudeOrderedNorm θ d z * (θ^[d]) z := by
    simp only [similitudeOrderedNorm, List.range_succ, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]
  induction m with
  | zero => simp [similitudeOrderedNorm]
  | succ m ih =>
    rw [hsucc, hsucc, ih, iterate_map_mul θ m, iterate_map_mul θ m, iterate_map_inv θ m,
      Function.iterate_succ_apply]
    group

private theorem isSimilitudeStableNorm_of_twistedConj {k F : Type} [Field k] [Field F] [Algebra k F]
    {G H : GroupScheme (Spec (CommRingCat.of k))} (j : G ⟶ H) (τ : Aut H) (l : ℕ)
    (hτ : τ ^ l = 1) (g : G.affinePoints (CommAlgCat.of k F))
    (y u : H.affinePoints (CommAlgCat.of k F))
    (h : IsSimilitudeStableNorm j τ l g
      (y⁻¹ * u * H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k F) y)) :
    IsSimilitudeStableNorm j τ l g u := by
  let A := CommAlgCat.of k F
  let θ := H.affinePointsTarget τ.asIso.hom A
  have hcyc : (θ^[l]) y = y := by
    rw [affinePointsTarget_aut_pow, hτ]
    change H.affinePointsTarget (𝟙 H) A y = y
    simp [affinePointsTarget_apply]
  have hnorm := similitudeOrderedNorm_twistedConj θ l y u
  rw [hcyc] at hnorm
  have hc : SimilitudeStablyConjugate (similitudeOrderedNorm θ l u)
      (similitudeOrderedNorm θ l (y⁻¹ * u * θ y)) := by
    refine ⟨geometricPointMap (F := F) H y, Subgroup.mem_top _, ?_⟩
    rw [MonoidHom.id_apply, hnorm, map_mul, map_mul, map_inv]
  exact hc.trans h

end Norm

section Trace

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator

/-- Local cutoff regularity supplies the representatives for the two compact trace formulas. -/
theorem similitudeGlobalTraceInputsOfCutoff : SimilitudeGlobalTraceInputsOfCutoff D := by
  intro d d' σ S U W f φ hv hc
  have hfinite := SimilitudeTensorTest.finiteConvolutionSum k G f
  have hfinite' := SimilitudeTensorTest.finiteConvolutionSum k H φ
  have hclass := isTraceClass_similitudeIntegratedAction_of_finiteConvolutionSum k G iG d _ hfinite
  have hclass' := isTraceClass_similitudeIntegratedAction_of_finiteConvolutionSum k H iH d' _ hfinite'
  change SimilitudeGlobalTraceInputs D d d' σ f.global φ.global
  refine ⟨hfinite, hclass, hclass', isTraceClass_precomp _ _ hclass', ?_, ?_⟩
  · apply similitudeOrdinaryTraceExpansion_of_isTraceClass k G iG d f.global _ _ hclass
    rintro q ⟨x, hx⟩
    have hlocal := atFinite_ne_zero_of_average_ne_zero d f hv hx
    have hregular := hc.1 _ (subset_tsupport _ hlocal)
    let p := atPlace k G (.inr D.v₁)
    have hconj : IsSimilitudeRegularAt iG D.v₁ true ((p x)⁻¹ * p q.val * p x) := by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] using hregular
    have hq := isSimilitudeRegularAt_conj d.central D.v₁ _ (p x) hconj
    change IsSimilitudeRegularAt iG D.v₁ true (p q.val)
    rwa [show p x * ((p x)⁻¹ * p q.val * p x) * (p x)⁻¹ = p q.val by group] at hq
  · apply similitudeTwistedTraceExpansion_of_isTraceClass k H iH d' σ φ.global _ _ hclass'
    rintro q ⟨x, hx⟩
    have hlocal := atFinite_ne_zero_of_average_ne_zero d' φ hv hx
    obtain ⟨g, hg, hnorm⟩ := hc.2 _ (subset_tsupport _ hlocal)
    have hτ : τ ^ l = 1 := by
      rw [← unitGaloisAutHom_apply, ← map_pow, D.cyclic.pow_eq_one, map_one]
    refine ⟨g, hg, isSimilitudeStableNorm_of_twistedConj j τ l hτ g (atPlace k H (.inr D.v₁) x) _ ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv,
      normOneAut_val, atPlace_map] at hnorm
    exact hnorm

end Trace

end Langlands.BaseChange.Unitary
