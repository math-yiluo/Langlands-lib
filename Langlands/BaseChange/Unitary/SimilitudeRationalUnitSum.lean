import Langlands.BaseChange.Unitary.SimilitudeProductLevels
import Langlands.BaseChange.Unitary.SimilitudeCompactTraceExpansion
import Langlands.BaseChange.Unitary.SimilitudeUnitStableSum
import Langlands.BaseChange.ExactNormTwistedMatching
import Langlands.Analysis.Local.QuotientMass
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding

/-! # Positivity of ordinary unit sums at rational points -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "A" => AdelicGroupPoints k G
local notation "A₁" => normOneSubgroup k G
local notation "Γ" => rationalNormOneSubgroup k G
local notation "V" => Langlands.Global.FinitePlace k
local notation "Gv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)

/-- The ordinary orbit of a rational point is closed in the full adelic group. -/
theorem SimilitudeTraceNormalization.isClosed_rationalOrbit
    (d : SimilitudeTraceNormalization k G i) (g : RationalGroupPoints k G) :
    IsClosed (Set.range fun x : A => x⁻¹ * rational k G g * x) := by
  let := d.finiteIndex
  let : CompactSpace (PositiveRationalQuotient k G T i) := d.compact
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let : CompactSpace (LeftQuotient Γ) :=
    (positiveQuotientHomeomorph k G T i d.injective PUnit e d.central).symm.compactSpace
  have hΓ := isDiscrete_rationalNormOneSubgroup k G
  let : DiscreteTopology Γ := SetLike.isDiscrete_iff_discreteTopology.mp hΓ
  let r := rationalNormOne k G g
  have h : IsClosed (Set.range fun x : A₁ => x⁻¹ * r * x) :=
    Langlands.Shimura.HarrisClozel.isClosed_twistedOrbit_of_compactQuotient
      Γ ((Γ).isClosed_of_isDiscrete hΓ) (ContinuousMulEquiv.refl A₁) (fun _ hx => hx)
      (show r ∈ Γ from ⟨g, rfl⟩)
  have he : Set.range (fun x : A => x⁻¹ * rational k G g * x) =
      Subtype.val '' (Set.range fun x : A₁ => x⁻¹ * r * x) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      let p := normOneProjection k G T i d.injective PUnit e d.central
      have hm : x⁻¹ * rational k G g * x ∈ A₁ := by
        have hN : (normOneSubgroup k G).Normal := inferInstance
        have hmem := hN.conj_mem (rational k G g) r.property x⁻¹
        rwa [inv_inv] at hmem
      let y : A₁ := ⟨_, hm⟩
      refine ⟨y, ⟨p x, ?_⟩, rfl⟩
      have hr : p (rational k G g) = r := normOneProjection_normOne k G T i d.injective PUnit e d.central r
      have hy : p (x⁻¹ * rational k G g * x) = y :=
        normOneProjection_normOne k G T i d.injective PUnit e d.central y
      rwa [map_mul, map_mul, map_inv, hr] at hy
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.val, rfl⟩
  rw [he]
  exact (isClosed_normOneSubgroup k G).isClosedEmbedding_subtypeVal.isClosedMap _ h

/-- Replace a single adelic component and pull the closed orbit back. -/
theorem SimilitudeTraceNormalization.isClosed_placeOrbit
    (d : SimilitudeTraceNormalization k G i) (g : RationalGroupPoints k G) (v : V) :
    IsClosed (Set.range fun x : Gv v => x⁻¹ * atPlace k G (.inr v) (rational k G g) * x) := by
  let a := rational k G g
  let p := atPlace k G (.inr v)
  let j := ofPlace k G (.inr v)
  let f (z : Gv v) := a * j ((p a)⁻¹ * z)
  have hf : Continuous f := continuous_const.mul
    ((continuous_ofPlace k G (.inr v)).comp (continuous_const.mul continuous_id))
  have he : Set.range (fun x : Gv v => x⁻¹ * p a * x) =
      f ⁻¹' (Set.range fun x : A => x⁻¹ * a * x) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨j x, ?_⟩
      apply ext_atPlace k G
      intro w
      unfold f j p
      rw [map_mul, map_mul, map_inv, map_mul]
      by_cases hw : w = Sum.inr v
      · subst w
        rw [atPlace_ofPlace_same, atPlace_ofPlace_same, mul_inv_cancel_left]
      · rw [atPlace_ofPlace_of_ne k G _ _ hw, atPlace_ofPlace_of_ne k G _ _ hw,
          inv_one, one_mul]
    · rintro ⟨x, hx⟩
      refine ⟨p x, ?_⟩
      have hz := congrArg p hx
      change p (x⁻¹ * a * x) = p (a * j ((p a)⁻¹ * z)) at hz
      rw [map_mul, map_mul, map_inv, map_mul, show p (j ((p a)⁻¹ * z)) = _ from
        atPlace_ofPlace_same k G _ _, mul_inv_cancel_left] at hz
      exact hz
  rw [he]
  exact (d.isClosed_rationalOrbit g).preimage hf

section Mass

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] {b : Measure X}

/-- The nonnegative real mass of the part of the centralizer quotient
where the conjugate lies in the level, using the real measure convention. -/
def similitudeUnitOrbitalMass (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) b)
    (J : OpenSubgroup X) (x : X) : ℝ≥0 :=
  ⟨(m.quotient x).real (twistedOrbitFunction (MonoidHom.id X) x id ⁻¹' (J : Set X)),
    measureReal_nonneg⟩

theorem similitudeUnitOrbitalMass_eq (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) b)
    (J : OpenSubgroup X) (x : X) :
    m.value ((J : Set X).indicator (fun _ => (1 : ℂ))) x = (similitudeUnitOrbitalMass m J x : ℂ) := by
  let θ := MonoidHom.id X
  let p := twistedOrbitFunction θ x id
  have hp : Continuous p := by
    apply (leftQuotient_isOpenQuotientMap (twistedCentralizer θ x)).isQuotientMap.continuous_iff.mpr
    change Continuous (fun z : X => z⁻¹ * x * z)
    fun_prop
  have he : twistedOrbitFunction θ x ((J : Set X).indicator (fun _ => (1 : ℂ))) =
      (p ⁻¹' (J : Set X)).indicator (fun _ => (1 : ℂ)) := by
    funext q
    induction q using Quotient.inductionOn with
    | h z =>
      change (J : Set X).indicator (fun _ => (1 : ℂ)) (p ⟦z⟧) = _
      by_cases h : p ⟦z⟧ ∈ (J : Set X)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ⟦z⟧ ∈ p ⁻¹' (J : Set X) from h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show ⟦z⟧ ∉ p ⁻¹' (J : Set X) from h)]
  unfold SimilitudeLocalOrbitalMeasures.value twistedOrbitalIntegral
  rw [he, integral_indicator_const _ (J.isOpen.preimage hp).measurableSet,
    Complex.real_smul, mul_one]
  rfl

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem similitudeUnitOrbitalMass_pos (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) b)
    (J : OpenSubgroup X) (hc : IsCompact (J : Set X)) (x : X)
    (h : IsClosed (Set.range fun z : X => z⁻¹ * x * z)) (z : X) (hz : z⁻¹ * x * z ∈ J) :
    0 < similitudeUnitOrbitalMass m J x := by
  let θ := MonoidHom.id X
  let p := twistedOrbitFunction θ x id
  have hp := isClosedEmbedding_twistedOrbitFunction_id θ continuous_id x h
  let := m.centralizerRightInvariant x
  let := m.rightInvariant
  let := (m.compatible x).regular
  let := (m.compatible x).isOpenPosMeasure
  have hne : (p ⁻¹' (J : Set X)).Nonempty := ⟨leftQuotientMap (twistedCentralizer θ x) z, hz⟩
  exact ENNReal.toReal_pos ((J.isOpen.preimage hp.continuous).measure_pos (m.quotient x) hne).ne'
    (hp.isCompact_preimage hc).measure_lt_top.ne

/-- Positivity requires a closed orbit for just one representative meeting the level. -/
theorem similitudeUnitSum_pos (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) b)
    (J : OpenSubgroup X) (hc : IsCompact (J : Set X)) (x : X) (hx : x ∈ J)
    (h : IsClosed (Set.range fun z : X => z⁻¹ * x * z)) {p : X → Prop} (hp : p x)
    (a : SimilitudeFibreRepresentatives (MonoidHom.id X) p) :
    ∃ c : ℝ≥0, 0 < c ∧
      (∑ s, m.value ((J : Set X).indicator (fun _ => (1 : ℂ))) (a.point s)) = (c : ℂ) := by
  obtain ⟨s, z, _, hz⟩ := a.covers x hp
  change z⁻¹ * a.point s * z = x at hz
  have hs : IsClosed (Set.range fun u : X => u⁻¹ * a.point s * u) := by
    suffices he : Set.range (fun u : X => u⁻¹ * a.point s * u) =
        Set.range (fun u : X => u⁻¹ * x * u) by rwa [he]
    rw [← hz]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨z⁻¹ * u, by group⟩
    · rintro ⟨u, rfl⟩
      exact ⟨z * u, by group⟩
  refine ⟨∑ j, similitudeUnitOrbitalMass m J (a.point j), ?_, ?_⟩
  · exact Finset.sum_pos' (fun _ _ => zero_le) ⟨s, Finset.mem_univ _,
      similitudeUnitOrbitalMass_pos m J hc (a.point s) hs z (hz.symm ▸ hx)⟩
  · simp only [similitudeUnitOrbitalMass_eq, NNReal.coe_sum, Complex.ofReal_sum]

end Mass

/-- At each place where the rational point belongs to the level, the ordinary
unit sum is positive for every compatible family and representative system. -/
theorem SimilitudeTraceNormalization.unitSum_pos (d : SimilitudeTraceNormalization k G i)
    (g : RationalGroupPoints k G) (v : V) (J : OpenSubgroup (Gv v))
    (hc : IsCompact (J : Set (Gv v))) (hg : atPlace k G (.inr v) (rational k G g) ∈ J)
    {b : Measure (Gv v)} (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) b)
    (a : SimilitudeFibreRepresentatives (MonoidHom.id _)
      (SimilitudeStablyConjugate (atPlace k G (.inr v) (rational k G g)))) :
    ∃ c : ℝ≥0, 0 < c ∧
      (∑ s, m.value ((J : Set (Gv v)).indicator (fun _ => (1 : ℂ))) (a.point s)) = (c : ℂ) := by
  let := finiteCompletion_secondCountableTopology k v
  let : SecondCountableTopology (Gv v) := G.affinePointsSecondCountableTopology
    (placeCompletion k (.inr v))
  exact similitudeUnitSum_pos m J hc _ hg (d.isClosed_placeOrbit g v)
    ⟨1, Subgroup.mem_top _, by rw [inv_one, one_mul, map_one, mul_one]⟩ a

/-- Uniform in the local orbital data and representatives. -/
theorem similitudeUnitStableSum_via_productLevels : SimilitudeUnitStableSum := by
  intro k _ _ G _ _ S U
  have hev (y : AdelicGroupPoints k G) :
      ∀ᶠ v in cofinite, atPlace k G (.inr v) y ∈ U.level v :=
    (eventually_mem_similitudeProductLevel (G := G) U.level U.openProduct
      (isCompact_singleton (x := y))).mono fun _ hv => hv y rfl
  refine ⟨hev, ?_⟩
  intro i d f g
  filter_upwards [hev (rational k G g), S.finite_toSet.compl_mem_cofinite] with v hv hs m a
  have he : (f.atFinite v : _ → ℂ) = (U.level v : Set _).indicator (fun _ => (1 : ℂ)) :=
    funext (f.unitAway v hs)
  rw [he]
  exact d.unitSum_pos g v (U.level v) (U.compactLevel v) hv m a

end Langlands.BaseChange.Unitary
