import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitLetterCosets
import Langlands.Covering.KazhdanPatterson.KPJointSplitAbel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints Langlands.TraceFormula
open scoped Pointwise Classical CompactlySupported
variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "A" => Adeles F
local notation "Z" => ordinaryDiagonal F
local notation "K" => jordanCompact F
local notation "B" => jordanBorel F
local notation "P" => Adeles F × (↥K)
local notation "U" => fun x : A => normOneShear F (Multiplicative.ofAdd x)
open Unramified Correspondence Unramified.MinusculeCosets
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
local notation "G" => GeneralLinear 2 E.Carrier
local notation "H" => sphericalOpenSubgroup E 1
local notation "κ" => E.canonicalTopologicalData.ResidueField
local notation "I" => CosetIndex κ 2 1
local notation "T" => C_c(↥N, ℂ)

/-- The action of the local representatives on the upper triangular coordinates.
The shift of the shear coordinate can depend on the original diagonal. -/
structure SplitAbelShifts where
  j : G →* (↥N)
  diagonal : Finset (Fin 2) → (↥Z)
  offset : I → (↥Z) → A
  compact : ∀ k : K, ∃ b : H, ∀ y : G, j (b.val * y * b.val⁻¹) = k.val⁻¹ * j y * k.val
  trace : ∀ (a : I) (z : Z), (j (splitTraceRep E a))⁻¹ * z.val =
    (z * diagonal a.1.1).val * (U) (offset a z)
  det : ∀ s : Bool, (j (splitDetRep E s))⁻¹ =
    (if s then (diagonal {0} * diagonal {1})⁻¹ else diagonal {0} * diagonal {1}).val

namespace SplitAbelShifts
variable {F E} (D : SplitAbelShifts F E)

/-- Left convolution of the test by a local spherical letter. -/
def insert (i : Fin 3) (s : Bool) (u : T) (g : N) : ℂ :=
  splitLetterIntegral E i s fun y => u ((D.j y)⁻¹ * g)

/-- The compact factor can be moved past the inserted letter. -/
theorem kernel_insert {i : Fin 3} {s : Bool} {u v : T} (hv : ∀ g, v g = D.insert i s u g)
    (z : Z) (r : P) : splitAbelKernel F v z r = splitLetterIntegral E i s
      (fun y => u (r.2.val⁻¹ * ((D.j y)⁻¹ * z.val * (U) r.1) * r.2.val)) := by
  obtain ⟨b,hb⟩ := D.compact r.2
  rw [splitAbelKernel,hv,insert,← splitLetterIntegral_conj E i s _ b]
  refine congrArg (splitLetterIntegral E i s) (funext fun y => ?_)
  rw [hb]
  congr 1
  group

variable {u v : C_c(↥(AdelicGL.determinantNormOne F 2), ℂ)}
  (hu : ∀ k ∈ sphericalOpenSubgroup E 1, ∀ g, u (D.j k * g) = u g)
include hu in
private theorem kernel_fixed (z : Z) (r : P) (y k : G) (hk : k ∈ H) :
    u (r.2.val⁻¹ * ((D.j (y*k))⁻¹ * z.val * (U) r.1) * r.2.val) =
    u (r.2.val⁻¹ * ((D.j y)⁻¹ * z.val * (U) r.1) * r.2.val) := by
  obtain ⟨b,hb⟩ := D.compact r.2
  rw [← hu (b.val * k⁻¹ * b.val⁻¹) (mul_mem (mul_mem b.property (inv_mem hk)) (inv_mem b.property))
    (r.2.val⁻¹ * ((D.j y)⁻¹ * z.val * (U) r.1) * r.2.val),hb,map_mul D.j,map_inv D.j]
  congr 1
  group

include hu in
theorem kernel_trace (hv : ∀ g, v g = D.insert 1 false u g) (z : Z) (r : P) :
    splitAbelKernel F v z r = ∑ a : I,
      splitAbelKernel F u (z * D.diagonal a.1.1) (D.offset a z + r.1,r.2) := by
  rw [D.kernel_insert hv,splitLetterIntegral_trace E _ (D.kernel_fixed hu z r)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hadd (x y : A) : (U) (x+y) = (U) x * (U) y :=
    (normOneShear F).map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  simp only [D.trace,splitAbelKernel,hadd,mul_assoc]

/-- The shift for either determinant letter. -/
def detShift (s : Bool) : Z :=
  if s then (D.diagonal {0} * D.diagonal {1})⁻¹ else D.diagonal {0} * D.diagonal {1}

include hu in
theorem kernel_det (s : Bool) (hv : ∀ g, v g = D.insert 2 s u g) (z : Z) (r : P) :
    splitAbelKernel F v z r = splitAbelKernel F u (z * D.detShift s) r := by
  rw [D.kernel_insert hv,splitLetterIntegral_det E s _ (D.kernel_fixed hu z r)]
  have he : (D.j (splitDetRep E s))⁻¹ * z.val = (z * D.detShift s).val := by
    rw [D.det,ordinaryDiagonal_commute F z]
    rfl
  rw [he]
  rfl

private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (Adeles F)] [BorelSpace (Adeles F)]
  (μA : Measure (Adeles F)) [IsAddHaarMeasure μA]
  (μK : Measure (↥(jordanCompact F)))

local notation "ν" => Measure.prod μA μK
variable (w : (↥(ordinaryDiagonal F)) → Adeles F × (↥(jordanCompact F)) → ℂ)

include hu in
/-- The weighted trace recurrence needs only integrability at the shifted
diagonals and invariance under the combined changes of variables. -/
theorem transform_trace [SFinite μK] (hv : ∀ g, v g = D.insert 1 false u g) (z : Z)
    (hw : ∀ (a : I) (r : P), w (z * D.diagonal a.1.1) (D.offset a z + r.1,r.2) = w z r)
    (hi : ∀ a : I, Integrable (fun r => w (z * D.diagonal a.1.1) r *
      splitAbelKernel F u (z * D.diagonal a.1.1) r) ν) :
    splitAbelTransform F μA μK v w z =
      E.canonicalTopologicalData.residueCardinality * splitAbelTransform F μA μK u w (z * D.diagonal {0}) +
        splitAbelTransform F μA μK u w (z * D.diagonal {1}) := by
  let e (a : I) : P ≃ᵐ P := (MeasurableEquiv.addLeft (D.offset a z)).prodCongr (MeasurableEquiv.refl _)
  have hp (a : I) : MeasurePreserving (e a) ν ν :=
    (measurePreserving_add_left μA (D.offset a z)).prod (MeasurePreserving.id μK)
  let f (a : I) (r : P) := w (z * D.diagonal a.1.1) r * splitAbelKernel F u (z * D.diagonal a.1.1) r
  have he (r : P) : w z r * splitAbelKernel F v z r = ∑ a : I, f a (e a r) := by
    rw [D.kernel_trace hu hv,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hw a r]
    rfl
  unfold splitAbelTransform
  simp_rw [he]
  rw [integral_finsetSum (f := fun a r => f a (e a r)) _ (fun a _ => (hp a).integrable_comp_of_integrable (hi a))]
  refine sum_splitTraceRep E (fun t => splitAbelTransform F μA μK u w (z * D.diagonal t)) ?_
  exact fun a => (hp a).integral_comp' (f a)

omit [BorelSpace (A)] [IsAddHaarMeasure μA] in
include hu in
theorem transform_det (s : Bool) (hv : ∀ g, v g = D.insert 2 s u g) (z : Z)
    (hw : ∀ r, w (z * D.detShift s) r = w z r) :
    splitAbelTransform F μA μK v w z = splitAbelTransform F μA μK u w (z * D.detShift s) := by
  simp only [splitAbelTransform,D.kernel_det hu s hv, hw]

end SplitAbelShifts
end Langlands.KazhdanPatterson.RankTwoMoments
