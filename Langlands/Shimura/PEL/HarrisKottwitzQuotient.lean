import Langlands.Global.AdelicWeilNormOneQuotient
import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.Shimura.PEL.HarrisTaylorCMAutomorphicPeterssonForm

/-! # The norm-one adelic realization of the Harris quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open NumberField _root_.Algebra
open Langlands.Global Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.KottwitzReal
open scoped NNReal Classical

namespace Langlands.Shimura.KottwitzGlobal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "σ" => D.rationalInvolution
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup n I d
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "chart" => C.realSimilitudesHomeomorph
local notation "z" => harrisSplitCentralScalar n I d

/-- The adelic norm-one group and the quotient by the positive real scalars are the same
topological group. The equivalence keeps the finite coordinate and normalizes the real point. -/
def normOneAdelicEquiv : cmHarrisAdelicNormOne D C ≃ₜ* QuotientPoints σ := by
  let e : cmHarrisAdelicNormOne D C →* QuotientPoints σ :=
    { toFun := fun g => (normalizedHom σ ((chart).symm g.val.1), g.val.2)
      map_one' := Prod.ext (by
        change normalizedHom σ ((chart).symm 1) = 1
        simp only [map_one]) rfl
      map_mul' := fun g h => Prod.ext (by
        change normalizedHom σ ((chart).symm (g.val.1 * h.val.1)) =
          normalizedHom σ ((chart).symm g.val.1) * normalizedHom σ ((chart).symm h.val.1)
        simp only [map_mul]) rfl }
  let u : QuotientPoints σ → Gℝ × Gf := fun x => (chart x.1.val, x.2)
  let s : QuotientPoints σ → cmHarrisAdelicNormOne D C := fun x =>
    ⟨((u x).1 * z (cmHarrisAdelicNormRoot D C (u x)), (u x).2),
      cmHarrisAdelicNormalize_mem D C (u x)⟩
  have he : Function.Injective e := (e.ker_eq_bot_iff).mp (by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro g hg
    change e g = 1 at hg
    have hf : g.val.2 = 1 := congrArg (fun x : QuotientPoints σ => x.2) hg
    have hr : normalized σ ((chart).symm g.val.1) = 1 :=
      congrArg (fun x : QuotientPoints σ => x.1) hg
    have hν := C.realSimilitudesEquiv_multiplier D.totallyRealBasis ((chart).symm g.val.1)
    change (harrisArchimedeanInvolution n I d).multiplier (chart ((chart).symm g.val.1)) =
      multiplier σ ((chart).symm g.val.1) at hν
    rw [ContinuousMulEquiv.apply_symm_apply] at hν
    have hN := (mem_cmHarrisAdelicNormOne D C g.val).mp g.property
    rw [cmHarrisAdelicMultiplierNorm_apply, hf, hν] at hN
    have habs : |(multiplier σ ((chart).symm g.val.1) : ℝ)| = 1 := by
      simpa only [map_one, NNReal.coe_one, mul_one] using hN
    have hscale : scale σ ((chart).symm g.val.1) = 1 := by
      apply Units.ext
      change Real.sqrt |(multiplier σ ((chart).symm g.val.1) : ℝ)| = 1
      rw [habs, Real.sqrt_one]
    have hreal := scalarPoint_mul_normalized σ ((chart).symm g.val.1)
    rw [hscale, hr, map_one] at hreal
    have hreal' : (chart).symm g.val.1 = 1 := by
      simpa only [one_mul, Subgroup.coe_one] using hreal.symm
    apply Subtype.ext
    exact Prod.ext ((chart).symm.injective (hreal'.trans (map_one _).symm)) hf)
  have hs : Function.RightInverse s e := by
    intro x
    change (normalized σ ((chart).symm (s x).val.1), x.2) = (x.1, x.2)
    refine Prod.ext ?_ rfl
    change normalized σ ((chart).symm (chart x.1.val * z (cmHarrisAdelicNormRoot D C (u x)))) = x.1
    rw [← (harrisSplitCentralScalar_commute n I d (cmHarrisAdelicNormRoot D C (u x)) _).eq,
      map_mul, ContinuousMulEquiv.symm_apply_apply]
    change normalized σ (cmHarrisRealPoint D C (z (cmHarrisAdelicNormRoot D C (u x))) *
      x.1.val) = x.1
    rw [cmHarrisRealPoint_splitCentralScalar]
    exact normalized_scalarPoint_mul_normOne σ
      ⟨_, cmHarrisAdelicNormRoot_mem D C (u x)⟩ x.1
  refine ⟨⟨⟨e, s, fun g => he (hs (e g)), hs⟩, e.map_mul⟩, ?_, ?_⟩
  · change Continuous (fun g : cmHarrisAdelicNormOne D C =>
      (normalized σ ((chart).symm g.val.1), g.val.2))
    exact ((continuous_normalized σ).comp ((chart).symm.continuous.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)
  · change Continuous (fun x : QuotientPoints σ =>
      (⟨((u x).1 * z (cmHarrisAdelicNormRoot D C (u x)), (u x).2), _⟩ :
        cmHarrisAdelicNormOne D C))
    have hu : Continuous u := ((chart).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact (((continuous_fst.comp hu).mul ((continuous_harrisSplitCentralScalar n I d).comp
      ((continuous_cmHarrisAdelicNormRoot D C).comp hu))).prodMk
        (continuous_snd.comp hu)).subtype_mk _

@[simp] theorem normOneAdelicEquiv_diagonal (a : (σ).similitudes) :
    normOneAdelicEquiv D C ⟨cmHarrisAdelicDiagonal D C a, cmHarrisAdelicDiagonal_mem D C a⟩ =
      rationalPoint σ a := by
  change (normalized σ ((chart).symm (C.rationalMap a)), (σ).finiteAdelicDiagonal a) =
    (normalized σ ((σ).diagonalPoints ℝ a), (σ).finiteAdelicDiagonal a)
  refine Prod.ext ?_ rfl
  change normalized σ ((chart).symm (C.rationalMap a)) = normalized σ ((σ).diagonalPoints ℝ a)
  rw [← C.realSimilitudesHomeomorph_diagonal, ContinuousMulEquiv.symm_apply_apply]

theorem map_normOneAdelicRationalLattice :
    (cmHarrisAdelicRationalLattice D C).map (normOneAdelicEquiv D C).toMonoidHom =
      rationalSubgroup σ := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := (mem_cmHarrisAdelicRationalLattice D C x).mp hx
    refine ⟨a, ?_⟩
    rw [← normOneAdelicEquiv_diagonal D C a]
    exact congrArg (normOneAdelicEquiv D C) (Subtype.ext ha)
  · rintro ⟨a, rfl⟩
    exact ⟨⟨cmHarrisAdelicDiagonal D C a, cmHarrisAdelicDiagonal_mem D C a⟩,
      ⟨a, rfl⟩, normOneAdelicEquiv_diagonal D C a⟩

include C in
/-- The rational subgroup is discrete in the split-centre quotient. -/
theorem isDiscrete_rationalSubgroup : IsDiscrete (rationalSubgroup σ : Set (QuotientPoints σ)) := by
  rw [← map_normOneAdelicRationalLattice D C, Subgroup.coe_map]
  exact (isDiscrete_cmHarrisAdelicRationalLattice D C).image
    (normOneAdelicEquiv D C).toHomeomorph.isEmbedding.isInducing

include C in
/-- The split-centre quotient modulo rational points is compact in the division-algebra case. -/
theorem compactSpace_rationalQuotient (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    CompactSpace (LeftCosetSpace (rationalSubgroup σ)) := by
  let h := LeftCosetSpace.congrHomeomorph _ _ (normOneAdelicEquiv D C)
    (map_normOneAdelicRationalLattice D C)
  let : CompactSpace (LeftCosetSpace (cmHarrisAdelicRationalLattice D C)) :=
    compactSpace_cmHarrisAdelicNormOneQuotient D C hdiv
  exact h.compactSpace

/-- The rational map into the split-centre quotient is injective by its finite coordinate. -/
theorem rationalPoint_injective {B : Type} [Ring B] [Algebra ℚ B]
    (σ' : AlgebraInvolution ℚ B) : Function.Injective (rationalPoint σ') := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (RingOfIntegers ℚ)
  let v : Global.FinitePlace ℚ := ⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField (K := ℚ))⟩
  let ev : FiniteAdeles ℚ →+* v.adicCompletion ℚ := RestrictedProduct.evalRingHom _ v
  let : Nontrivial (FiniteAdeles ℚ) := ev.domain_nontrivial
  intro a b hab
  exact σ'.diagonalPoints_injective (FiniteAdeles ℚ)
    (congrArg (fun x : QuotientPoints σ' => x.2) hab)

end Langlands.Shimura.KottwitzGlobal
