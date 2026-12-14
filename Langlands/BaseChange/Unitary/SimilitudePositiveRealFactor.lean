import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.BaseChange.Unitary.SimilitudeDiagonalHaarComparisonProof
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.Global.AdelicCentralPositiveHeightProof
import Langlands.Analysis.Local.QuotientMass

/-! # A nonzero real orbital factor from a positive scalar test -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

open private similitudeRealCentralAverage from Langlands.BaseChange.Unitary.SimilitudeRationalClasses
open private diagonal_isHaar from Langlands.BaseChange.Unitary.SimilitudeDiagonalHaarComparisonProof

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
  {I : Type} [Fintype I] {n : ℕ}

local notation "X" => InfiniteAdelicGroupPoints k G
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "A" => intrinsicSubgroup k T
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "K" => SimilitudeArchCompact I n
local notation "Z" => (infinite k G).comp (positivePointMap k G T i)

private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩

/-- A test depending only on the real scalar coordinates, with nonnegative
real part everywhere and strictly positive real part at the parameter. -/
def SimilitudePositiveRealFactor (a : SimilitudeArchimedeanChart i I n) (x : X)
    (f : C_c(X, ℂ)) : Prop :=
  (∀ y z, (a.coordinates y).1 = (a.coordinates z).1 → f y = f z) ∧
  (∀ y, 0 ≤ (f y).re) ∧ 0 < (f x).re

omit [LocallyOfFiniteType G.X.hom] in
private theorem compact_real_quotient (a : SimilitudeArchimedeanChart i I n) (x : X) :
    IsCompact (Set.univ : Set (LeftQuotient (twistedCentralizer (MonoidHom.id X) x))) := by
  let C := twistedCentralizer (MonoidHom.id X) x
  let p : K → LeftQuotient C := fun t => leftQuotientMap C (a.coordinates.symm (1, t))
  have hp : Continuous p := (leftQuotient_isOpenQuotientMap C).continuous.comp
    (a.coordinates.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hsurj : Function.Surjective p := by
    intro q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    refine ⟨(a.coordinates y).2, Quotient.sound ?_⟩
    change QuotientGroup.rightRel C (a.coordinates.symm (1, (a.coordinates y).2)) y
    rw [QuotientGroup.rightRel_apply]
    let b := y * (a.coordinates.symm (1, (a.coordinates y).2))⁻¹
    have hb : a.coordinates b = ((a.coordinates y).1, 1) := by
      simp [b, Prod.ext_iff]
    change b⁻¹ * x * b = x
    apply a.coordinates.injective
    rw [map_mul, map_mul, map_inv, hb]
    ext <;> simp [mul_comm]
  rw [← Set.range_eq_univ.mpr hsurj]
  exact isCompact_range hp

omit [LocallyOfFiniteType G.X.hom] in
private theorem closedEmbedding_real_diagonal [IsClosedImmersion i.hom.hom.left] :
    IsClosedEmbedding Z := by
  have he : IsEmbedding (ofInfinite k G) :=
    IsEmbedding.of_leftInverse (infinite_ofInfinite k G) (infinite k G).continuous
      (ofInfinite k G).continuous
  apply IsClosedEmbedding.of_comp he
  have h : ofInfinite k G ∘ Z = positivePointMap k G T i := by
    funext r
    change pair k G (infinite k G (positivePointMap k G T i r)) 1 = _
    rw [← RepresentationGrowth.finite_positivePointMap k T i isSplitTorus_gm r, pair_projections]
  rw [h]
  exact isClosedEmbedding_positivePointMap k G T i

/-- The diagonal average has nonzero orbital integral for every compatible
choice of quotient measures. -/
theorem SimilitudePositiveRealFactor.value_ne_zero [IsClosedImmersion i.hom.hom.left]
    {a : SimilitudeArchimedeanChart i I n} {x : X} {f : C_c(X, ℂ)}
    (hf : SimilitudePositiveRealFactor a x f)
    {vol : Measure X} (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) vol) :
    m.value (similitudeRealCentralAverage G i f) x ≠ 0 := by
  let := positiveIsTopologicalGroup k T PUnit e
  let := positiveLocallyCompactSpace k T PUnit e
  let := diagonal_isHaar k
  let b : A → X := fun r => Z r * x
  have hb : IsClosedEmbedding b :=
    (Homeomorph.mulRight x).isClosedEmbedding.comp (closedEmbedding_real_diagonal (i := i))
  have hi : Integrable (f ∘ b) (similitudeDiagonalHaar k) :=
    (f.continuous.comp hb.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_isClosedEmbedding hb)
  have hn : similitudeRealCentralAverage G i f x ≠ 0 := by
    have hp : 0 < (∫ r, (f ∘ b) r ∂similitudeDiagonalHaar k).re := by
      have hr : (∫ r, ((f ∘ b) r).re ∂similitudeDiagonalHaar k) =
          (∫ r, (f ∘ b) r ∂similitudeDiagonalHaar k).re := integral_re hi
      rw [← hr]
      refine integral_pos_of_integrable_nonneg_nonzero (x := (1 : A)) (f := fun r => ((f ∘ b) r).re)
        (Complex.continuous_re.comp (f.continuous.comp hb.continuous)) hi.re
        (fun r => hf.2.1 (b r)) ?_
      simpa only [Function.comp_apply, b, map_one, one_mul] using hf.2.2.ne'
    exact fun h => hp.ne' (by change similitudeRealCentralAverage G i f x = 0 at h
                              change (similitudeRealCentralAverage G i f x).re = 0
                              rw [h, Complex.zero_re])
  have heq : twistedOrbitFunction (MonoidHom.id X) x (similitudeRealCentralAverage G i f) =
      fun _ => similitudeRealCentralAverage G i f x := by
    funext q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    rw [twistedOrbitFunction_mk]
    apply integral_congr_ae
    filter_upwards with r
    apply hf.1
    simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, MonoidHom.id_apply]
    rw [mul_comm (a.coordinates y).1⁻¹, inv_mul_cancel_right]
  let := m.rightInvariant
  let := m.centralizerRightInvariant x
  obtain ⟨hp, ht⟩ := (m.compatible x).measure_pos_lt_top
    (compact_real_quotient a x) isOpen_univ ⟨leftQuotientMap _ 1, Set.mem_univ _⟩
  unfold SimilitudeLocalOrbitalMeasures.value twistedOrbitalIntegral
  rw [heq, integral_const]
  exact smul_ne_zero (ENNReal.toReal_pos hp.ne' ht.ne).ne' hn

end Langlands.BaseChange.Unitary
