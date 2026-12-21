import Langlands.Covering.KazhdanPatterson.KPRankTwoCoverRemainder

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open GeneralLinear (scalar)
variable {K : Type} [Field K]
local notation "X" => RationalGL K 2
local notation "D" => ConjClasses X

/-- The rational conjugacy class with scalar entry `a`. -/
def scalarClass (a : Kˣ) : D := ConjClasses.mk (scalar a : X)

theorem mk_eq_scalarClass {x : X} {a : Kˣ} : ConjClasses.mk x = scalarClass a ↔ x = scalar a := by
  refine ⟨fun h => ?_, fun h => congrArg ConjClasses.mk h⟩
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
  have hc : Commute (scalar a : X) g := Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [← hc.eq,mul_inv_cancel_right] at hg
  exact hg.symm

theorem scalarClass_injective : Function.Injective (scalarClass (K := K)) :=
  fun _ _ h => GeneralLinear.scalar_injective (by decide : 0 < 2) (mk_eq_scalarClass.mp h)

theorem scalarClass_singular (a : Kˣ) : ¬ IsRegularClass (scalarClass a) := by
  rw [scalarClass,isRegularClass_mk,show (scalar a : X) =
    Langlands.GeneralLinear.Iwasawa.diagonalUnits (fun _ : Fin 2 => a) from Units.ext rfl,
    kp_isRegularSemisimple_diagonalUnits_iff]
  exact fun h => (by decide : (0 : Fin 2) ≠ 1) (h (show (fun _ : Fin 2 => a) 0 = (fun _ : Fin 2 => a) 1 from rfl))

/-- Scalar entries represented in a finite set of rational classes. -/
def scalarIndices (L : Finset D) : Finset Kˣ :=
  L.preimage scalarClass scalarClass_injective.injOn

/-- The nonscalar part of the singular support. -/
def nonscalarSingularClasses (L : Finset D) : Finset D :=
  (singularClasses L).filter fun d => d ∉ Set.range scalarClass

theorem mem_scalarIndices {a : Kˣ} {L : Finset D} : a ∈ scalarIndices L ↔ scalarClass a ∈ L :=
  Finset.mem_preimage

theorem sum_singularClasses (L : Finset D) (f : D → ℂ) :
    ∑ d ∈ singularClasses L, f d =
      (∑ a ∈ scalarIndices L, f (scalarClass a)) + ∑ d ∈ nonscalarSingularClasses L, f d := by
  rw [← Finset.sum_filter_add_sum_filter_not (singularClasses L) (· ∈ Set.range scalarClass) f]
  congr 1
  symm
  refine Finset.sum_bij (fun a _ => scalarClass a) (fun a ha => Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨mem_scalarIndices.mp ha,scalarClass_singular a⟩,a,rfl⟩)
    (fun _ _ _ _ h => scalarClass_injective h) ?_ (fun _ _ => rfl)
  intro d hd
  obtain ⟨hd,a,rfl⟩ := Finset.mem_filter.mp hd
  exact ⟨a,mem_scalarIndices.mpr (Finset.mem_filter.mp hd).1,rfl⟩

theorem tsum_scalarClass (a : Kˣ) (f : X → ℂ) :
    ∑' x : {x : X // ConjClasses.mk x = scalarClass a}, f x.val = f (scalar a) := by
  rw [tsum_eq_single ⟨scalar a,rfl⟩]
  exact fun x hx => (hx (Subtype.ext (mk_eq_scalarClass.mp x.property))).elim

variable [NumberField K]
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2

theorem adelic_scalar_central (a : Kˣ) (g : AdelicGL K 2) :
    Commute (AdelicGL.rational K 2 (scalar a)) g := by
  rw [AdelicGL.rational, Matrix.GeneralLinearGroup.map_scalar]
  exact Matrix.GeneralLinearGroup.scalar_commute _ _

theorem normOne_scalar_central (a : Kˣ) (g : H) : Commute (R (scalar a)) g :=
  Subtype.ext (adelic_scalar_central a g.val).eq

theorem rationalClassKernel_scalar (F : H → ℂ) (a : Kˣ) (q : LeftQuotient Δ) :
    rationalClassKernel Δ R F (scalarClass a) q = F (R (scalar a)) := by
  unfold rationalClassKernel
  refine (tsum_scalarClass a (fun x => F (q.out⁻¹ * R x * q.out))).trans ?_
  rw [mul_assoc, (normOne_scalar_central a q.out).eq, inv_mul_cancel_left]

theorem rationalClassPeriod_scalar (ν : Measure (LeftQuotient Δ)) (F : H → ℂ)
    (A : Set (LeftQuotient Δ)) (a : Kˣ) :
    rationalClassPeriod Δ R ν F A (scalarClass a) = ν.real A • F (R (scalar a)) := by
  simp only [rationalClassPeriod, rationalClassKernel_scalar, setIntegral_const]

open scoped CompactlySupported

theorem mem_ordinary_scalarIndices (F : C_c(↥H, ℂ)) (a : Kˣ) :
    a ∈ scalarIndices (ordinaryClasses K F) ↔ F (R (scalar a)) ≠ 0 := by
  rw [mem_scalarIndices,ordinaryClasses,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨x,hx,g,hg⟩
    rw [mk_eq_scalarClass.mp hx,mul_assoc,(normOne_scalar_central a g).eq,inv_mul_cancel_left] at hg
    exact hg
  · exact fun h => ⟨scalar a,rfl,1,by simpa using h⟩

end Langlands.KazhdanPatterson.RankTwoMoments
