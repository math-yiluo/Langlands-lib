import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.Covering.KazhdanPatterson.KPTraceGoodPowers
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPTraceCoverData
import Langlands.Covering.KazhdanPatterson.KPCuspidalGlobalCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.CenterExponent

/-! # Rational powers on the regular semisimple locus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands _root_.Polynomial
open NumberField IsDedekindDomain Filter Global.AdelicFunctoriality
open scoped Classical
open private root_pow_at_place from Langlands.Covering.KazhdanPatterson.KPTracePowerDescent

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ} [NeZero n]

/-- Local powers at almost all finite places descend for regular semisimple
matrices, including those whose characteristic polynomial is reducible. -/
theorem exists_gl_pow_of_regular_eventually_pow (hζ : (primitiveRoots n K).Nonempty)
    (g : GeneralLinear r K) (hg : IsRegularSemisimple g)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ x : GeneralLinear r (v.adicCompletion K), x ^ n = baseChange K (v.adicCompletion K) r g) :
    ∃ x : GeneralLinear r K, x ^ n = g := by
  have he := (regularMatrixCentralizerAlgebra K r g.val hg).1
  obtain ⟨I, _, E, hF, hA, d, hE⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K (AdjoinRoot g.val.charpoly)).mp he
  let a := Units.map d.toAlgHom.toMonoidHom (charpolyRootUnit g hg)
  have hroot (i : I) : ∃ b : (E i)ˣ, b.val ^ n = a.val i := by
    let L := E i
    let : Module.Finite K L := (hE i).1
    let : NumberField L := NumberField.of_module_finite K L
    have hζL : (primitiveRoots n L).Nonempty := by
      obtain ⟨ζ, hζ⟩ := hζ
      exact ⟨_, (mem_primitiveRoots (NeZero.pos n)).mpr
        ((isPrimitiveRoot_of_mem_primitiveRoots hζ).map_of_injective (algebraMap K L).injective)⟩
    let f := (Pi.evalRingHom E i).comp d.toAlgHom.toRingHom
    let u : Lˣ := Units.map (Pi.evalRingHom E i).toMonoidHom a
    have ha : g.val.charpoly.eval₂ (algebraMap K L) u.val = 0 := by
      have hf : f.comp (algebraMap K (AdjoinRoot g.val.charpoly)) = algebraMap K L := by
        ext x
        exact congrFun (d.commutes x) i
      change g.val.charpoly.eval₂ (algebraMap K L) (f (charpolyRootUnit g hg).val) = 0
      rw [charpolyRootUnit_val, ← hf, ← hom_eval₂]
      exact (congrArg f (AdjoinRoot.eval₂_root _)).trans (map_zero f)
    have hlocal : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in cofinite,
        ∃ b : w.adicCompletion L, b ^ n = algebraMap L (w.adicCompletion L) u.val := by
      filter_upwards [(tendsto_under_cofinite (K := K) (L := L)).eventually h] with w hw
      obtain ⟨x, hx⟩ := hw
      exact root_pow_at_place g hg u.val ha (w.under (𝓞 K)) w hx
    obtain ⟨b, hb⟩ := Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow
      (NeZero.ne n) hζL (a := u) hlocal
    exact ⟨b, (Units.val_pow_eq_pow_val b n).symm.trans (congrArg Units.val hb)⟩
  choose b hb using hroot
  let y : (∀ i, E i)ˣ := ⟨fun i => (b i).val, fun i => ↑(b i)⁻¹,
    funext fun i => (b i).val_inv, funext fun i => (b i).inv_val⟩
  have hy : y ^ n = a := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact funext fun i => (Pi.pow_apply _ _ _).trans (hb i)
  let z := Units.map d.symm.toAlgHom.toMonoidHom y
  have hz : z ^ n = charpolyRootUnit g hg := by
    unfold z
    rw [← map_pow, hy]
    exact Units.ext (d.symm_apply_apply _)
  refine ⟨Units.map (charpolyRootEvaluation g.val).toMonoidHom z, ?_⟩
  rw [← map_pow, hz]
  apply Units.ext
  change charpolyRootEvaluation g.val (charpolyRootUnit g hg).val = g.val
  rw [charpolyRootUnit_val, charpolyRootEvaluation_root]

open GeneralLinear (scalar)
open Langlands.Global KTheory GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {c : ℤ}

/-- Under the coprimality condition at full rank a trace central scalar
can be absorbed into the power. -/
theorem exists_scalar_root_of_traceCentral {F : Type*} [Field F]
    (hζ : (primitiveRoots n F).Nonempty) (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    {a : Fˣ} (ha : a ∈ kpTraceCentralScalars Fˣ n r c) : ∃ b : Fˣ, b ^ n = a := by
  obtain ⟨ζ, hmem⟩ := hζ
  have hp := (mem_primitiveRoots (NeZero.pos n)).mp hmem
  have hu : IsPrimitiveRoot (Units.mk0 ζ (hp.ne_zero (NeZero.ne n))) n :=
    IsPrimitiveRoot.coe_units_iff.mp hp
  rw [mem_kpTraceCentralScalars, exists_pow_eq_zpow_iff n (NeZero.pos n) hu,
    show (r : ℤ) - 1 + 2 * r * c = (r : ℤ) * (1 + 2*c) - 1 by ring,
    (h1 r hr le_rfl).2, Nat.div_one] at ha
  exact ha

/-- Regular semisimple rational elements that are powers over the ground field. -/
def kpRegularPowers (K : Type*) [Field K] (n r : ℕ) : Set (GeneralLinear r K) :=
  {g | IsRegularSemisimple g ∧ ∃ x : GeneralLinear r K, x ^ n = g}

theorem mem_kpRegularPowers_iff_eventually (hζ : (primitiveRoots n K).Nonempty)
    (g : GeneralLinear r K) : g ∈ kpRegularPowers K n r ↔ IsRegularSemisimple g ∧
      ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
        ∃ x : GeneralLinear r (v.adicCompletion K), x ^ n = baseChange K (v.adicCompletion K) r g := by
  refine ⟨?_, fun h => ⟨h.1, exists_gl_pow_of_regular_eventually_pow hζ g h.1 h.2⟩⟩
  rintro ⟨hg, x, rfl⟩
  exact ⟨hg, Eventually.of_forall fun v => ⟨_, (map_pow (baseChange K (v.adicCompletion K) r) x n).symm⟩⟩

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {hζ : (primitiveRoots n K).Nonempty}
  (C : KPTraceCoverData hζ r c)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- On the regular semisimple locus, good rational classes are precisely the
rational powers under the full rank coprimality condition. -/
theorem good_regular_iff_pow (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (g : GeneralLinear r K) (hg : IsRegularSemisimple g) :
    IsGoodCoverElement P (C.rationalLift g) ↔ ∃ x : GeneralLinear r K, x ^ n = g := by
  constructor
  · intro hγ
    apply exists_gl_pow_of_regular_eventually_pow hζ g hg
    apply Eventually.of_forall
    intro v
    obtain ⟨a,x,ha,hx⟩ := WeilHilbertSymbol.exists_local_power_of_good hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff v kpGoodRegularSupport (by omega) (C.rationalLift g) hγ hg (hρ g)
    obtain ⟨b,hb⟩ := exists_scalar_root_of_traceCentral
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v) hr h1 ha
    let f := (finitePlaceCompletionRingEquiv v).toRingHom
    refine ⟨Matrix.GeneralLinearGroup.map f (scalar b * x), ?_⟩
    have he : Matrix.GeneralLinearGroup.map f
        (baseChange K (HeightOneSpectrum.adicAbv K v).Completion r g) =
        baseChange K (v.adicCompletion K) r g := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      rw [Matrix.GeneralLinearGroup.map_apply, baseChange_apply_apply, baseChange_apply_apply]
      change finitePlaceCompletionRingEquiv v
        (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion (g.val i j)) = _
      rw [finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply]
      rfl
    have hc : Commute (scalar b) x := Matrix.GeneralLinearGroup.scalar_commute b x
    rw [← he, ← map_pow, hc.mul_pow, ← map_pow, hb, hx]
  · rintro ⟨x, rfl⟩
    have hA (z : rootsOfUnity n K) : z ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property)
    rw [map_pow, ← one_mul (C.rationalLift x ^ n)]
    exact good_central_mul_rational_pow P (kpNumberFieldAdelicProjection_ker_le_center C.datum)
      (kpNumberFieldAdelicProjection_ker_pow C.datum hA) hg (hρ x) (Subgroup.one_mem _)

theorem mem_kpRegularPowers_iff_good (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (g : GeneralLinear r K) : g ∈ kpRegularPowers K n r ↔
      IsRegularSemisimple g ∧ IsGoodCoverElement P (C.rationalLift g) :=
  and_congr_right fun hg => (C.good_regular_iff_pow hr h1 g hg).symm

end KPTraceCoverData
end Langlands.KazhdanPatterson
