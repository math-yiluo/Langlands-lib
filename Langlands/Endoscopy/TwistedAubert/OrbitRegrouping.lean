import Langlands.Representation.Aubert.CorrectedSupportOrbitQuotient
import Langlands.Representation.Aubert.General.CorrectedGradedReduction
import Langlands.Representation.Induction.CompactTransitivityProof
import Langlands.Representation.Induction.SmoothTransitivity
import Langlands.Representation.Induction.SurjectivityProof
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Regrouping induced orbit sections under an enlargement of the acting subgroup -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.OrbitRegrouping
open Induction Geometric QuotientIntegration
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u v
section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P Q : Subgroup G} {w : G}

section
variable [LocallyCompactSpace G] [CompactSpace (Induction.LeftQuotient P)]

private theorem compact_representatives (hp : IsClosed (P : Set G)) (hq : IsClosed (Q : Set G))
    (hle : P ≤ Q) : ∃ C : Set Q, IsCompact C ∧
      ∀ q : Q, ∃ p : P, ∃ c ∈ C, Subgroup.inclusion hle p * c = q := by
  obtain ⟨D,hD,hd⟩ := leftQuotient_exists_isCompact_image P hp isCompact_univ
  refine ⟨Subtype.val ⁻¹' D,hq.isClosedEmbedding_subtypeVal.isCompact_preimage hD,fun q => ?_⟩
  have he : quotientMap P q.val ∈ leftQuotientMap P '' D := hd.symm ▸ Set.mem_univ _
  obtain ⟨c,hc,hcq⟩ := he
  have hx : q.val * c⁻¹ ∈ P := QuotientGroup.rightRel_apply.mp (Quotient.exact hcq)
  have hcQ : c ∈ Q := by
    simpa only [inv_inv] using Q.inv_mem ((Q.mul_mem_cancel_left q.property).mp (hle hx))
  refine ⟨⟨_,hx⟩,⟨c,hcQ⟩,hc,Subtype.ext ?_⟩
  exact inv_mul_cancel_right q.val c
end

variable (hle : P ≤ Q) (hs : ∀ t : orbitStabilizer P Q w, (t.val : G) ∈ P)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ P V)

/-- The compact induction that describes the orbit with representative `w⁻¹`. -/
abbrev piece (Q : Subgroup G) (w : G) :=
  compactInduced (orbitStabilizer P Q w) (σ.comp (stabilizerToInducing P Q w))

local notation "A" => piece σ P w
local notation "B" => piece σ Q w
local notation "H" => orbitStabilizer P Q w
local notation "L" => orbitStabilizer P P w
local notation "τ" => σ.comp (stabilizerToInducing P P w)
local notation "π" => σ.comp (stabilizerToInducing P Q w)

include hs in
private def inner (f : SmoothFunctions P A) (g : G) : SmoothFunctions H π := by
  let K := f.property.choose
  have hK := f.property.choose_spec
  refine smoothFunctionOf H π (fun q => eval L τ (eval P A f (q.val * g)).val 1)
    (fun t q => ?_) (conjOpenSubgroup Q K g) (fun k q => ?_)
  · let p : P := ⟨_,hs t⟩
    let a : L := ⟨p,t.property⟩
    have he := congrArg (fun y => eval L τ y.val 1) (eval_covariant P A f p (q.val * g))
    change eval L τ (eval P A f (p.val * (q.val * g))).val 1 =
      eval L τ (eval P A f (q.val * g)).val (1 * p) at he
    rw [one_mul] at he
    have he' := eval_covariant L τ (eval P A f (q.val * g)).val a 1
    rw [mul_one] at he'
    change eval L τ (eval P A f (p.val * q.val * g)).val 1 = _
    rw [mul_assoc,he]
    exact he'
  · have hk : g⁻¹ * ((k : Q) : G) * g ∈ K := mem_conjOpenSubgroup.mp k.property
    have he := congrArg (fun F : EquivariantFunctions P A => F.val (q.val * g)) (hK ⟨_,hk⟩)
    change eval P A f (q.val * g * (g⁻¹ * ((k : Q) : G) * g)) = eval P A f (q.val * g) at he
    rw [mul_assoc,mul_assoc, mul_inv_cancel_left,← mul_assoc] at he
    change eval L τ (eval P A f (q.val * ((k : Q) : G) * g)).val 1 = _
    rw [he]

variable [LocallyCompactSpace G] [CompactSpace (Induction.LeftQuotient P)]
    (hp : IsClosed (P : Set G)) (hq : IsClosed (Q : Set G))

include hle hp hq hs in
private theorem inner_compact (f : SmoothFunctions P A) (g : G) :
    IsCompact (quotientSupport H (eval H π (inner hs σ f g))) := by
  classical
  let : LocallyCompactSpace P := hp.locallyCompactSpace
  obtain ⟨C,hC,hcover⟩ := compact_representatives hp hq hle
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let S := Set.range (fun c : C => eval P A f ((c.val : G) * g))
  have hf : S.Finite := ((eval_isLocallyConstant P A f).comp_continuous
    ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const)).range_finite
  choose D hD hquot using fun y : CompactFunctions L τ =>
    leftQuotient_exists_isCompact_image L (isClosed_orbitStabilizer P P w hp) y.property
  let E : Set Q := ⋃ y ∈ S, (fun z : P × Q => Subgroup.inclusion hle z.1 * z.2) '' (D y ×ˢ C)
  have hE : IsCompact E := hf.isCompact_biUnion fun y _ =>
    ((hD y).prod hC).image (((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun z => hle z.1.property)).mul continuous_snd)
  apply (hE.image (leftQuotient_isOpenQuotientMap H).continuous).of_isClosed_subset
    (isClosed_quotientSupport H π (inner hs σ f g))
  rintro _ ⟨q,hq',rfl⟩
  obtain ⟨p,c,hc,rfl⟩ := hcover q
  let y := eval P A f (c.val * g)
  have hy : eval L τ y.val p ≠ 0 := by
    change eval L τ (eval P A f (p.val * c.val * g)).val 1 ≠ 0 at hq'
    rw [mul_assoc,eval_covariant] at hq'
    change eval L τ y.val (1 * p) ≠ 0 at hq'
    rwa [one_mul] at hq'
  have he : quotientMap L p ∈ quotientSupport L (eval L τ y.val) := ⟨p,hy,rfl⟩
  rw [← hquot y] at he
  obtain ⟨d,hd,hdp⟩ := he
  have hpd : p * d⁻¹ ∈ L := QuotientGroup.rightRel_apply.mp (Quotient.exact hdp)
  refine ⟨Subgroup.inclusion hle d * c, Set.mem_iUnion.mpr ⟨y,
    Set.mem_iUnion.mpr ⟨⟨⟨c,hc⟩,rfl⟩,⟨(d,c),⟨hd,hc⟩,rfl⟩⟩⟩, Quotient.sound ?_⟩
  apply QuotientGroup.rightRel_apply.mpr
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,← map_inv,← map_mul]
  exact hpd

include hle hp hq hs in
/-- Regroup orbit coefficients by evaluating at the identity after translation. -/
def regroup (f : SmoothFunctions P A) : SmoothFunctions Q B := by
  let K := f.property.choose
  have hK := f.property.choose_spec
  refine smoothFunctionOf Q B (fun g => ⟨inner hs σ f g, inner_compact hle hs σ hp hq f g⟩)
    (fun q g => ?_) K (fun k g => ?_)
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext t
    change eval L τ (eval P A f (t.val * (q.val * g))).val 1 =
      eval L τ (eval P A f (t.val * q.val * g)).val 1
    rw [mul_assoc]
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext t
    have he := congrArg (fun F : EquivariantFunctions P A => F.val (t.val * g)) (hK k)
    change eval P A f (t.val * g * (k : G)) = eval P A f (t.val * g) at he
    change eval L τ (eval P A f (t.val * (g * (k : G)))).val 1 =
      eval L τ (eval P A f (t.val * g)).val 1
    rw [← mul_assoc, he]

include hle hp hq hs in
theorem regroup_eval (f : SmoothFunctions P A) (g : G) (p : P) :
    eval H π (eval Q B (regroup hle hs σ hp hq f) g).val (Subgroup.inclusion hle p) =
      eval L τ (eval P A f g).val p := by
  change eval L τ (eval P A f (p.val * g)).val 1 = _
  rw [eval_covariant]
  change eval L τ (eval P A f g).val (1 * p) = _
  rw [one_mul]

end

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    {P Q : Subgroup G} {w : G}
    (hle : P ≤ Q) (hs : ∀ t : orbitStabilizer P Q w, (t.val : G) ∈ P)
    (hp : IsClosed (P : Set G)) (hq : IsClosed (Q : Set G))
    (s : OpenOrbitSupportPair P P w) (t : OpenOrbitSupportPair P Q w)
    (X : Induction.SmoothRep.{0,u,v} ℂ P)

/-- The coefficient representation on vectors supported in the upper open set. -/
abbrev upper (t : OpenOrbitSupportPair P Q w) (X : Induction.SmoothRep.{0,u,v} ℂ P) :=
  ((rawSmoothSupportSubfunctor P Q t.upper t.upper_invariant).representation X.obj).ρ

theorem upper_smooth : IsSmooth (upper t X) := by
  intro y
  obtain ⟨K,hK⟩ := isSmooth_comp Q.subtype continuous_subtype_val
    (smoothInduced_smooth P X.obj.ρ) y.val
  exact ⟨K,fun k => Subtype.ext (hK k)⟩

variable [LocallyCompactSpace G] [CompactSpace (Induction.LeftQuotient P)]
    [SigmaCompactSpace G] [T2Space G]

open Langlands.Aubert.General.CorrectedFiltration
  (orbitRestriction orbitRestriction_eval orbitRestriction_surjective)

include hle hs hp hq in
/-- A section with upper-supported coefficients can be matched on the smaller
orbit by a section induced from the larger subgroup. -/
theorem match_orbit (f : SmoothFunctions P (upper s X)) :
    ∃ F : SmoothFunctions Q (upper t X), ∀ (g : G) (p : P),
      eval P X.obj.ρ (eval Q (upper t X) F g).val (w⁻¹ * p.val) =
        eval P X.obj.ρ (eval P (upper s X) f g).val (w⁻¹ * p.val) := by
  let a := smoothInducedMap P (orbitRestriction s hp hp X).hom f
  let b := regroup hle hs X.obj.ρ hp hq a
  obtain ⟨F,hF⟩ := smoothInductionSurjectivity G
    (fun K => compactOpenSubgroupBasis G K (K.isOpen.mem_nhds K.one_mem))
    Q hq _ _ (upper t X) (piece X.obj.ρ Q w) (upper_smooth t X)
    (compactInduced_smooth _ _) (orbitRestriction t hp hq X).hom
    (orbitRestriction_surjective t hp hq X) b
  refine ⟨F,fun g p => ?_⟩
  let q := Subgroup.inclusion hle p
  have he := congrArg (fun z => eval (orbitStabilizer P Q w) (X.obj.ρ.comp (stabilizerToInducing P Q w))
    (eval Q (piece X.obj.ρ Q w) z g).val q) hF
  exact (orbitRestriction_eval t hp hq X _ q).symm.trans
    (he.trans ((regroup_eval hle hs X.obj.ρ hp hq a g p).trans
      (orbitRestriction_eval s hp hp X _ p)))

end Langlands.Endoscopy.TwistedAubert.OrbitRegrouping
