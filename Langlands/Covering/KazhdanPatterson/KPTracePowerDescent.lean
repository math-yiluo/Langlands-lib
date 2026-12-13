import Langlands.BaseChange.RegularNormCentralizerAlgebra
import Langlands.Global.AdelicFunctoriality.Inclusion
import Langlands.Global.Arithmetic.LocalGlobalUnitPowers

/-! # Descent of powers of regular elliptic matrices -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands _root_.Polynomial
open NumberField IsDedekindDomain Filter Global.AdelicFunctoriality
open scoped Classical

open private charpolyRootEvaluation_unit from Langlands.BaseChange.RegularNormCentralizerAlgebra

variable {F : Type*} [Field F] {r n : ℕ}

/-- An `n`-th root of a regular matrix gives an `n`-th root of the tautological
class in its characteristic polynomial algebra. -/
theorem exists_charpolyRoot_pow_of_gl_pow (g : GeneralLinear r F)
    (hg : IsRegularSemisimple g) {x : GeneralLinear r F} (hx : x ^ n = g) :
    ∃ b : (AdjoinRoot g.val.charpoly)ˣ, b.val ^ n = AdjoinRoot.root g.val.charpoly := by
  obtain ⟨v, hv⟩ := regularCyclicBasis F r g.val hg
  obtain ⟨b, hb⟩ := charpolyRootEvaluation_unit g x v hv
    (by rw [← hx]; exact (Commute.refl x).pow_right n)
  refine ⟨b, charpolyRootEvaluation_injective g.val v hv ?_⟩
  have he : charpolyRootEvaluation g.val b.val = x.val := congrArg Units.val hb
  rw [map_pow, he, ← Units.val_pow_eq_pow_val, hx, charpolyRootEvaluation_root]

/-- The tautological root is a unit since the matrix is invertible. -/
def charpolyRootUnit (g : GeneralLinear r F) (hg : IsRegularSemisimple g) :
    (AdjoinRoot g.val.charpoly)ˣ :=
  (exists_charpolyRoot_pow_of_gl_pow g hg (pow_one g)).choose

@[simp] theorem charpolyRootUnit_val (g : GeneralLinear r F) (hg : IsRegularSemisimple g) :
    (charpolyRootUnit g hg).val = AdjoinRoot.root g.val.charpoly := by
  simpa only [charpolyRootUnit, pow_one] using
    (exists_charpolyRoot_pow_of_gl_pow g hg (pow_one g)).choose_spec

variable {K : Type*} [Field K] [NumberField K]

private theorem root_pow_at_place (g : GeneralLinear r K) (hg : IsRegularSemisimple g)
    {L : Type*} [Field L] [NumberField L] [Algebra K L] (a : L)
    (ha : g.val.charpoly.eval₂ (algebraMap K L) a = 0)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    {x : GeneralLinear r (v.adicCompletion K)} (hx : x ^ n = baseChange K (v.adicCompletion K) r g) :
    ∃ b : w.adicCompletion L, b ^ n = algebraMap L (w.adicCompletion L) a := by
  let y := baseChange K (v.adicCompletion K) r g
  have hy : y.val.charpoly = g.val.charpoly.map (algebraMap K (v.adicCompletion K)) :=
    Matrix.charpoly_map _ _
  obtain ⟨b, hb⟩ := exists_charpolyRoot_pow_of_gl_pow y (by
    unfold IsRegularSemisimple
    rw [hy]
    exact (show g.val.charpoly.Separable from hg).map) hx
  let j := FiniteExtension.completionMap v w
  let i := algebraMap L (w.adicCompletion L)
  have hj : j.comp (algebraMap K (v.adicCompletion K)) = i.comp (algebraMap K L) := by
    apply RingHom.ext
    intro z
    exact FiniteExtension.completionMap_coe v w z
  have hz : y.val.charpoly.eval₂ j (i a) = 0 := by
    rw [hy, eval₂_map, hj, ← hom_eval₂, ha, map_zero]
  refine ⟨AdjoinRoot.lift j (i a) hz b.val, ?_⟩
  rw [← map_pow, hb, AdjoinRoot.lift_root]

/-- A regular elliptic rational matrix which is an `n`-th power at almost all
finite places is an `n`-th power over the ground field in the presence of `μₙ`. -/
theorem exists_gl_pow_of_eventually_gl_pow [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (g : GeneralLinear r K) (hg : IsRegularElliptic g)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ x : GeneralLinear r (v.adicCompletion K), x ^ n = baseChange K (v.adicCompletion K) r g) :
    ∃ x : GeneralLinear r K, x ^ n = g := by
  let L := AdjoinRoot g.val.charpoly
  have : Fact (Irreducible g.val.charpoly) := ⟨hg.2⟩
  let : Module.Finite K L := (AdjoinRoot.powerBasis' g.val.charpoly_monic).finite
  let : NumberField L := NumberField.of_module_finite K L
  have hζL : (primitiveRoots n L).Nonempty := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨_, (mem_primitiveRoots (NeZero.pos n)).mpr
      ((isPrimitiveRoot_of_mem_primitiveRoots hζ).map_of_injective (algebraMap K L).injective)⟩
  let a : Lˣ := charpolyRootUnit g hg.1
  have ha : g.val.charpoly.eval₂ (algebraMap K L) a.val = 0 := by
    rw [show a.val = AdjoinRoot.root g.val.charpoly from charpolyRootUnit_val g hg.1]
    exact AdjoinRoot.eval₂_root _
  have hlocal : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in cofinite,
      ∃ b : w.adicCompletion L, b ^ n = algebraMap L (w.adicCompletion L) a.val := by
    filter_upwards [(tendsto_under_cofinite (K := K) (L := L)).eventually h] with w hw
    obtain ⟨x, hx⟩ := hw
    exact root_pow_at_place g hg.1 a.val ha (w.under (𝓞 K)) w hx
  obtain ⟨b, hb⟩ := Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow
    (NeZero.ne n) hζL (a := a) hlocal
  refine ⟨Units.map (charpolyRootEvaluation g.val).toMonoidHom b, ?_⟩
  rw [← map_pow, hb]
  apply Units.ext
  change charpolyRootEvaluation g.val (charpolyRootUnit g hg.1).val = g.val
  rw [charpolyRootUnit_val, charpolyRootEvaluation_root]

end Langlands.KazhdanPatterson
