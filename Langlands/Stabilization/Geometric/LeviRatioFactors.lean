import Langlands.Stabilization.Geometric.OrbitalProductScale
import Langlands.Stabilization.Geometric.LeviRecombinedRows

/-! Local measure and central character factors of the stable row normalization. -/

noncomputable section
set_option autoImplicit false

open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj NNReal

universe u w
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}

section Move
variable {j k : M.Indices V} {x : W.domain V j} {y : W.domain V k}
    {m : QuotientMeasure x} {n : QuotientMeasure y}

/-- Transport by conjugation followed by central translation. Central
translation identifies the two centralizers without changing the measure. -/
def OrbitalLift.MovedBy (m : QuotientMeasure x) (n : QuotientMeasure y)
    (z : W.Points V) : Prop :=
  ∃ g : W.domain V j, (⟨k,y.val⟩ : M.Points V) =
    ⟨j,W.embedAt V j z * MulAut.conj g.val x.val⟩ ∧ HEq n.ν (m.move g⁻¹).ν

theorem OrbitalLift.exists_movedBy (T : GeometricTests ζ V) (m : QuotientMeasure x)
    (hy : (⟨k,y.val⟩ : M.Points V) ∈ W.orbit (W.domain V) j x.val) :
    ∃ z : W.Points V, ∃ n : QuotientMeasure y, MovedBy m n z := by
  obtain ⟨z,g,e⟩ := hy
  obtain rfl : k = j := congrArg Sigma.fst e
  let t : W.domain V k := ⟨W.embedAt V k z,T.center_mem k z⟩
  have h : y = t * twistedConj (MonoidHom.id _) g⁻¹ x := by
    apply Subtype.ext
    rw [twistedConj_apply,inv_inv]
    exact eq_of_heq (Sigma.mk.inj e).2
  subst y
  obtain ⟨n,hn,_,_⟩ := orbitalRatioTranslate T (m.move g⁻¹) z
  exact ⟨z,n,g,e,hn⟩

theorem DistributionBasis.OrbitalRatio.moved {c : ζ.OrbitalClass V} {a : ℂˣ}
    (ha : B.OrbitalRatio c m a) {z : W.Points V} (h : MovedBy m n z) :
    B.OrbitalRatio c n ((ζ.onPlaces V z)⁻¹ * a) := by
  obtain ⟨g,e,hm⟩ := h
  obtain rfl : k = j := congrArg Sigma.fst e
  let t : W.domain V k := ⟨W.embedAt V k z,T.center_mem k z⟩
  have hy : y = t * twistedConj (MonoidHom.id _) g⁻¹ x := by
    apply Subtype.ext
    rw [twistedConj_apply,inv_inv]
    exact eq_of_heq (Sigma.mk.inj e).2
  subst y
  obtain ⟨n',hn',_,hr⟩ := orbitalRatioTranslate T (m.move g⁻¹) z
  have he : n.ν = n'.ν := eq_of_heq (hm.trans hn'.symm)
  have en : n = n' := by
    cases n
    cases n'
    congr
  rw [en]
  exact (hr B c a).mp (ha.conjugate g⁻¹)

end Move

namespace LeviMeasuredPlaces
open RegularOrbit
variable {K : ArchCompact W V} (D : LeviMeasuredPlaces.{u,w} ζ K)

/-- Local reference measures at the measured points, and the local
central translations relative to the chosen stable lifts. -/
structure LocalNormalization where
  reference : ∀ i (q : (D.places.tests i).Index), QuotientMeasure (D.argument i q).y
  shift : ∀ i, (D.places.tests i).Index → W.LocalPoints i.val

namespace LocalNormalization
variable {D} (R : D.LocalNormalization) {δ : ζ.RegularStableClass V}
    (A : D.FactorChoice δ) (N : B.RegularNormalization)

def weight (i : V) (q : (D.places.tests i).Index) : ℂˣ :=
  scaleUnit (D.argument i q).m (R.reference i q) *
    (ζ.localCharacter i.val (R.shift i q))⁻¹

def referenceProduct (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (p : FactorChoice.Allowed δ) :
    QuotientMeasure (D.lift (A.indices p.val) (A.argument hV p).property) :=
  productMeasure hV _ (fun i => R.reference i (A.indices p.val i))

/-- One central shift and one positive scale are common to the stable
class. Each volume comparison may use a different set. -/
def Matches (R : D.LocalNormalization) (A : D.FactorChoice δ) (N : B.RegularNormalization) : Prop :=
  ∃ (z : W.Points V) (b : ℝ≥0), b ≠ 0 ∧ ∀ p : FactorChoice.Allowed δ,
    ∃ n : QuotientMeasure (D.lift (A.indices p.val) (A.argument T.arch p).property),
      MovedBy ((N.lifts δ).measure ((factorEquiv δ T.arch).symm p)) n
        (z * (fun i => R.shift i (A.indices p.val i))) ∧
      MassRatio (R.referenceProduct A T.arch p) n b

set_option maxHeartbeats 900000 in
theorem ratio_factors (h : R.Matches A N) :
    ∃ a : ℂˣ, ∀ p : FactorChoice.Allowed δ,
      A.ratio N p = a * ∏ i, R.weight i (A.indices p.val i) := by
  obtain ⟨z,b,hb,hp⟩ := h
  obtain ⟨a,ha⟩ := N.orbitalRatio δ
  let u : ℂˣ := Units.mk0 (b : ℂ) (by exact_mod_cast hb)
  refine ⟨u * (ζ.onPlaces V z)⁻¹ * a,fun p => ?_⟩
  obtain ⟨n,hn,hm⟩ := hp p
  let d := (factorEquiv δ T.arch).symm p
  let q := A.indices p.val
  let hq := (A.argument T.arch p).property
  have he := (ha d).moved hn
  have hv := he.product (D.measures q hq) (fun i => R.reference i (q i)) hb hm
  have hs := (N.hasIntegral δ d).spec (y := D.lift q hq) (A.belongs T.arch p)
    (productMeasure T.arch _ (D.measures q hq))
  refine (hs.unique hv).trans ?_
  change (∏ i, scaleUnit (D.argument i (q i)).m (R.reference i (q i))) * u *
    ((ζ.onPlaces V (z * (fun i => R.shift i (q i))))⁻¹ * a) =
    u * (ζ.onPlaces V z)⁻¹ * a * ∏ i, R.weight i (q i)
  rw [map_mul,mul_inv]
  simp only [weight,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  change _ = u * (ζ.onPlaces V z)⁻¹ * a *
    ((∏ i, scaleUnit (D.argument i (q i)).m (R.reference i (q i))) *
      (ζ.onPlaces V (fun i => R.shift i (q i)))⁻¹)
  ac_rfl

theorem uniform_factors (h : D.CoversRegular)
    (hm : ∀ δ, R.Matches (localChoices h δ) N) :
    ∃ a : ζ.RegularStableClass V → ℂˣ, ∀ δ (p : FactorChoice.Allowed δ),
      (localChoices h δ).ratio N p = a δ * ∏ i, localRatios h R.weight δ i (p.val i) := by
  choose a ha using fun δ => R.ratio_factors (localChoices h δ) N (hm δ)
  exact ⟨a,ha⟩

end LocalNormalization
end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
