import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitDegreeMeasure
import Langlands.Analysis.Local.NormalSubgroupHaarModulus
import Langlands.Covering.KazhdanPatterson.KPTraceSplitMeasures
import Langlands.TraceFormula.TwistedOrbitalTermInvariance

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula
open Langlands.Global.GeneralLinearGroupPoints
open Set

variable {H : Type} [Group H] [TopologicalSpace H]

/-- Product coordinates on a left quotient, compatible with translation by the
original group. The given real degree is the first projection. -/
structure SplitCoordinates (Λ : Subgroup H) (D : LeftQuotient Λ → ℝ) where
  A : Type
  [group : CommGroup A]
  [top : TopologicalSpace A]
  [tg : IsTopologicalGroup A]
  [sep : T2Space A]
  [compact : CompactSpace A]
  [countableBase : SecondCountableTopology A]
  e : LeftQuotient Λ ≃ₜ ℝ × A
  fst : ∀ x, (e x).1 = D x
  mul : ∀ x y, e (leftQuotientMap Λ (x * y)) =
    (D (leftQuotientMap Λ x) + D (leftQuotientMap Λ y),
      (e (leftQuotientMap Λ x)).2 * (e (leftQuotientMap Λ y)).2)

namespace SplitCoordinates
attribute [instance] group top tg sep compact countableBase
variable {Λ : Subgroup H} {D : LeftQuotient Λ → ℝ} (S : SplitCoordinates Λ D)
local notation "p" => leftQuotientMap Λ

/-- Projection to the compact coordinate before passage to the quotient. -/
def part : H →* S.A := MonoidHom.mk' (fun x => (S.e (p x)).2)
  (fun x y => congrArg Prod.snd (S.mul x y))

variable [IsTopologicalGroup H]

theorem translate (x : H) (t : ℝ) (a : S.A) :
    rightTranslate Λ x (S.e.symm (t,a)) = S.e.symm (t + D (p x), S.part x * a) := by
  apply S.e.injective
  rw [S.e.apply_symm_apply]
  generalize hu : S.e.symm (t,a) = u
  induction u using Quotient.inductionOn with
  | h y =>
    have h : S.e (p y) = (t,a) := (S.e.symm_apply_eq.mp hu).symm
    change S.e (p (y*x)) = _
    rw [S.mul,← S.fst (p y),h]
    exact Prod.ext rfl (mul_comm _ _)

/-- A compact degree-zero fibre and an additive section give product coordinates. -/
theorem nonempty_of_section [SecondCountableTopology H] [T2Space (LeftQuotient Λ)]
    (hc : ∀ x y : H, x * y = y * x) (hD : Continuous D)
    (hm : ∀ x y, D (p (x*y)) = D (p x) + D (p y))
    (hk : IsCompact (D ⁻¹' {0})) (s : ℝ → H) (hs : Continuous s)
    (ha : ∀ t u, s (t+u) = s t * s u) (hd : ∀ t, D (p (s t)) = t) :
    Nonempty (SplitCoordinates Λ D) := by
  let : CommGroup H := { ‹Group H› with mul_comm := hc }
  let e := normalLeftQuotientHomeomorph Λ
  let d : H ⧸ Λ → ℝ := D ∘ e.symm
  have hd' : Continuous d := hD.comp e.symm.continuous
  have dm (x y : H ⧸ Λ) : d (x*y) = d x + d y := by
    refine QuotientGroup.induction_on x fun u => ?_
    exact QuotientGroup.induction_on y fun v => hm u v
  have d1 : d 1 = 0 := by simpa using (dm 1 1).symm
  have di (x : H ⧸ Λ) : d x⁻¹ = -d x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← dm,inv_mul_cancel,d1]
  let A : Subgroup (H ⧸ Λ) := {
    carrier := d ⁻¹' {0}
    one_mem' := d1
    mul_mem' := fun {x y} (hx : d x = 0) (hy : d y = 0) => show d (x*y) = 0 by rw [dm,hx,hy,add_zero]
    inv_mem' := fun {x} (hx : d x = 0) => show d x⁻¹ = 0 by rw [di,hx,neg_zero] }
  have hA : IsCompact (A : Set (H ⧸ Λ)) := e.symm.isCompact_preimage.mpr hk
  let : CompactSpace (↥A) := isCompact_iff_compactSpace.mp hA
  let : T2Space (H ⧸ Λ) := e.symm.isEmbedding.t2Space
  let : SecondCountableTopology (↥A) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let b : ℝ → H ⧸ Λ := fun t => QuotientGroup.mk (s t)
  have cb : Continuous b := QuotientGroup.continuous_mk.comp hs
  have db (t : ℝ) : d (b t) = t := hd t
  have bm (t u : ℝ) : b (t+u) = b t * b u := by simp [b,ha]
  let k : H ⧸ Λ → A := fun x => ⟨x * (b (d x))⁻¹, show d (x * (b (d x))⁻¹) = 0 by
    rw [dm,di,db,add_neg_cancel]⟩
  have km (x y : H ⧸ Λ) : k (x*y) = k x * k y := by
    apply Subtype.ext
    change x * y * (b (d (x*y)))⁻¹ = x * (b (d x))⁻¹ * (y * (b (d y))⁻¹)
    rw [dm,bm,mul_inv_rev]
    ac_rfl
  let E : (H ⧸ Λ) ≃ₜ ℝ × A := {
    toFun := fun x => (d x, k x)
    invFun := fun y => y.2.val * b y.1
    left_inv := fun x => inv_mul_cancel_right x _
    right_inv := by
      rintro ⟨t,x⟩
      change (d (x.val * b t), k (x.val * b t)) = (t,x)
      have he : d (x.val * b t) = t := by rw [dm,db,show d x.val = 0 from x.property,zero_add]
      refine Prod.ext he (Subtype.ext ?_)
      change x.val * b t * (b (d (x.val * b t)))⁻¹ = x.val
      rw [he,mul_inv_cancel_right]
    continuous_toFun := hd'.prodMk ((continuous_id.mul (cb.comp hd').inv).subtype_mk _)
    continuous_invFun := (continuous_subtype_val.comp continuous_snd).mul (cb.comp continuous_fst) }
  exact ⟨{ A := ↥A, e := e.trans E,
           fst := fun x => congrArg D (e.symm_apply_apply x),
           mul := fun x y => Prod.ext (hm x y) (km (QuotientGroup.mk x) (QuotientGroup.mk y)) }⟩

end SplitCoordinates

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Q" => LeftQuotient Λ

/-- Product coordinates for the rational quotient of the determinant norm-one diagonal. -/
theorem nonempty_diagonalSplitCoordinates [SecondCountableTopology (AdelicGL.determinantNormOne F 2)] :
    Nonempty (SplitCoordinates Λ (diagonalQuotientDegree F)) := by
  let : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
  let : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
  let : DiscreteTopology (Λ) := discreteTopology_subgroupOf Δ Z
  let : SecondCountableTopology (↥Z) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space (↥Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
  let : T1Space (↥Z) := T2Space.t1Space
  let : T2Space (Q) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  exact SplitCoordinates.nonempty_of_section (ordinaryDiagonal_commute F)
    (continuous_diagonalQuotientDegree F) (diagonalDegree_mul F)
    (isCompact_diagonalQuotientDegree_preimage F isCompact_singleton)
    (diagonalFlow F) (continuous_diagonalFlow F) (fun t u => Subtype.ext (splitAxis_add F t u))
    (diagonalDegree_flow F)

end Langlands.KazhdanPatterson.RankTwoMoments
