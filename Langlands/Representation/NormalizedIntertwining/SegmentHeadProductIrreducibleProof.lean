import Langlands.Representation.NormalizedIntertwining.GenericSegmentInputs
import Langlands.Representation.NormalizedIntertwining.GenericSegmentImageHead
import Langlands.Representation.Classification.TadicBlockBlocks
import Langlands.Representation.Classification.SpehUnitarizabilityProof
import Langlands.Representation.Smooth.IrreducibleClassDetection

/-!
# Irreducibility of products of twisted Speh heads (MW §I.9)

Proof of `Langlands.NormalizedIntertwining.SegmentHeadProductIrreducibleStatement`. The head
`J_l` of `δ_l[v_l + a + k] × ⋯ × δ_l[v_l + a]` is `ν^(c + v_l) u_l` with `c = a + k/2` and
`u_l = u(δ_l, k+1)` the Speh representation. Multiplying `ν^(-c) J_1 × ⋯ × ν^(-c) J_q` by
`ν^(-v_1) u_1 × ⋯ × ν^(-v_q) u_q` gives, in the Grothendieck ring, the class of the product
of the complementary series `ν^(v_l) u_l × ν^(-v_l) u_l`, which are irreducible and
unitarizable; by Bernstein that product is irreducible. If a product of two effective classes
is the class of an irreducible representation, each factor is the class of an irreducible
representation. See the paired Markdown.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace Langlands.NormalizedIntertwining.SegmentHeadProduct

open GeneralLinear PadicField.TopologicalData Aubert Aubert.SegmentPolynomialSurjectivity
open Classification Classification.TadicBlockRing Classification.TadicBlockBlocks

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)

attribute [local instance] ringR

/-! ### Factors of irreducible classes -/

/-- The total number of irreducible constituents, counted with multiplicity. -/
abbrev totalCount : GradedGrothendieckGroup.{uF, uV} F T →ₗ[ℤ] ℤ :=
  weightedCount F T fun _ _ => 1

theorem exists_coeff_ne_zero {x : GradedGrothendieckGroup.{uF, uV} F T} (hx : x ≠ 0) :
    ∃ m c, coeff F T m c x ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hx
  rw [eq_sum_basisClass F T x]
  refine Finset.sum_eq_zero fun m _ => ?_
  refine Finset.sum_eq_zero fun c _ => ?_
  have hc := h m c
  rw [coeff_apply] at hc
  rw [hc]
  exact zero_smul ℤ _

theorem one_le_totalCount {x : GradedGrothendieckGroup.{uF, uV} F T} (hx : IsEffective F T x)
    (hne : x ≠ 0) : 1 ≤ totalCount F T x := by
  change 1 ≤ weightedCount F T (fun _ _ => 1) x
  obtain ⟨m, c, hc⟩ := exists_coeff_ne_zero F T hne
  have h1 : 0 < coeff F T m c x := lt_of_le_of_ne (hx m c) (Ne.symm hc)
  have h2 := coeff_mul_le_weightedCount F T (w := fun _ _ => 1) (fun _ _ => zero_le_one) hx m c
  rw [mul_one] at h2
  omega

theorem basisClass_ne_zero (m : ℕ) (c : Label.{uF, uV} F T m) : basisClass F T m c ≠ 0 := by
  intro h
  have h1 := coeff_basisClass_self F T m c
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- If a product of two effective classes is an irreducible basis class, the first factor
is an irreducible basis class. -/
theorem eq_basisClass_of_mul_eq {x y : GradedGrothendieckGroup.{uF, uV} F T}
    (hx : IsEffective F T x) (hy : IsEffective F T y) {M : ℕ} {e : Label.{uF, uV} F T M}
    (h : x * y = basisClass F T M e) : ∃ m c, x = basisClass F T m c := by
  have := isDomain_R F T
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact basisClass_ne_zero F T M e h.symm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact basisClass_ne_zero F T M e h.symm
  obtain ⟨m, c, hc⟩ := exists_coeff_ne_zero F T hx0
  have hc1 : 1 ≤ coeff F T m c x := lt_of_le_of_ne (hx m c) (Ne.symm hc)
  refine ⟨m, c, ?_⟩
  by_contra hne
  have hz : IsEffective F T (x - basisClass F T m c) := isEffective_sub_basisClass F T hx hc1
  have hz0 : x - basisClass F T m c ≠ 0 := sub_ne_zero.mpr hne
  have hsplit : basisClass F T M e =
      basisClass F T m c * y + (x - basisClass F T m c) * y := by
    rw [← h]
    ring
  have hW := congrArg (totalCount F T) hsplit
  rw [map_add, weightedCount_basisClass] at hW
  have h1 := one_le_totalCount F T (isEffective_mul F T (isEffective_basisClass F T m c) hy)
    (mul_ne_zero (basisClass_ne_zero F T m c) hy0)
  have h2 := one_le_totalCount F T (isEffective_mul F T hz hy) (mul_ne_zero hz0 hy0)
  omega

/-- A finite-length representation whose class times an actual class is the class of an
irreducible representation is irreducible. -/
theorem isIrreducible_of_cls_mul_eq {N M K : ℕ}
    (P : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier))
    (hP : letI := T.topology; P.HasFiniteLength)
    (Q : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear M F.Carrier))
    (hQ : letI := T.topology; Q.HasFiniteLength)
    (R : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear K F.Carrier))
    (hR : letI := T.topology; R.IsIrreducible)
    (h : cls F T P hP * cls F T Q hQ =
      cls F T R (letI := T.topology; SmoothRep.hasFiniteLength_of_isIrreducible hR)) :
    letI := T.topology
    P.IsIrreducible := by
  let := T.topology
  rw [cls_eq_basisClass F T hR] at h
  obtain ⟨m, c, hmc⟩ := eq_basisClass_of_mul_eq F T
    (isEffective_gradedInclusion_ofRepresentation F T N P hP)
    (isEffective_gradedInclusion_ofRepresentation F T M Q hQ) h
  by_cases hm : m = N
  · subst hm
    obtain ⟨τ, hτ, rfl⟩ := SmoothRep.IrreducibleIsoClass.exists_eq c
    rw [basisClass_irreducibleIsoClass] at hmc
    have hcomp := congrArg (fun x : GradedGrothendieckGroup.{uF, uV} F T => x m) hmc
    simp only [gradedInclusion_apply_self] at hcomp
    exact SmoothRep.isIrreducible_of_class_eq_irreducible P τ hP hτ _ hcomp
  · exfalso
    have h1 := congrArg (coeff F T m c) hmc
    rw [coeff_basisClass_self, coeff_gradedInclusion_of_ne F T hm] at h1
    exact zero_ne_one h1

/-! ### Speh heads -/

/-- The Speh datum `(δ, k+1)` of a block `δ` of `GL_r`. -/
abbrev headDatum {r : ℕ} (hr : 0 < r) (k : ℕ)
    (δ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier)) :
    SpehDatum.{uF, uV} F T :=
  ⟨r, hr, k + 1, k.succ_pos, δ⟩

/-- An irreducible head `J` of `δ[v+a+k] × ⋯ × δ[v+a]`, twisted by `ν^(-(a+k/2))` and then by
`ν^(-v)`, represents the Speh representation `u(δ,k+1)`. -/
theorem isSpeh_of_isIrreducibleHead {r : ℕ} (hr : 0 < r) (k : ℕ)
    (δ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier))
    (hδ : (headDatum F T hr k δ).IsDiscreteSeries) (v a : ℝ)
    (J : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * r) F.Carrier))
    (hJ : letI := T.topology; Classification.IsIrreducibleHead
      (T.twistedProductInduced (BlockShape.uniform (k + 1) r hr) (fun _ => δ)
        (fun j => v + a + k - j)).representation J.representation) :
    (headDatum F T hr k δ).IsSpeh
      (T.segmentFactor (T.segmentFactor J (-(a + (k : ℝ) / 2))) (-v)) := by
  let := T.topology
  have h1 := isIrreducibleHead_translate T (BlockShape.uniform (k + 1) r hr) (fun _ => δ)
    (fun j => v + a + k - j) (-(a + (k : ℝ) / 2)) J hJ
  have h2 := isIrreducibleHead_translate T (BlockShape.uniform (k + 1) r hr) (fun _ => δ)
    _ (-v) _ h1
  have hexp : (fun i : Fin (BlockShape.uniform (k + 1) r hr).length =>
      -v + (-(a + (k : ℝ) / 2) + (v + a + k - i))) = (headDatum F T hr k δ).exponent := by
    funext i
    simp only [headDatum, SpehDatum.exponent]
    push_cast
    ring
  rw [hexp] at h2
  refine ⟨hδ, ⟨h2.1, h2.2.choose, h2.2.choose_spec.1⟩, fun π' hπ' => ?_⟩
  obtain ⟨hπ'irr, q, hq⟩ := hπ'
  obtain ⟨e⟩ := h2.nonempty_equiv_of_quotient hπ'irr q hq
  exact ⟨SmoothRep.mkIso e⟩

/-- For the Speh representation `u = u(δ,k+1)` of a discrete-series datum and `|α| < 1/2`,
the complementary series `ν^α u × ν^(-α) u` is irreducible and unitarizable. -/
theorem complementaryProduct_irreducible_unitarizable {r : ℕ} (hr : 0 < r) (k : ℕ)
    (δ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier))
    (hδ : (headDatum F T hr k δ).IsDiscreteSeries)
    (u : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * r) F.Carrier))
    (hu : (headDatum F T hr k δ).IsSpeh u) (hM : 0 < (k + 1) * r)
    (α : ℝ) (hα : α ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    letI := T.topology
    (complementaryProduct F T hM u α).IsIrreducible ∧
      IsUnitarizable (complementaryProduct F T hM u α).representation := by
  let := T.topology
  have hu' : u.IsIrreducible ∧ IsUnitarizable u.representation :=
    ⟨hu.2.1.1, spehUnitarizability F T _ hδ u hu⟩
  have hirr : ∀ β ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
      (complementaryProduct F T hM u β).IsIrreducible := by
    intro β hβ
    by_cases hβ0 : β = 0
    · subst hβ0
      refine (bernsteinUnitaryProductIrreducibility F T _ (BlockShape.uniform 2 _ hM) _
        fun i => ⟨?_, ?_⟩).1
      · exact (SmoothRep.isIrreducible_twist_iff _
          (T.isOpen_ker_determinantPowerCharacter _ _) u).mpr hu'.1
      · have hz : (if (i : ℕ) = 0 then (0 : ℝ) else -0) = 0 := by simp
        change IsUnitarizable
          (T.segmentFactor u (if (i : ℕ) = 0 then (0 : ℝ) else -0)).representation
        rw [hz]
        exact (isUnitarizable_iff_of_equiv
          (SmoothRep.equivOfIso (segmentFactorZeroIso F T u))).mpr hu'.2
    · exact spehComplementaryIrreducibility F T _ hδ u hu β hβ hβ0
  exact ⟨hirr α hα, (complementarySeriesUnitarity F T _ hM u (1 / 2) hu'.1 hu'.2
    (by norm_num) hirr).1 α hα⟩

end Langlands.NormalizedIntertwining.SegmentHeadProduct

namespace Langlands.NormalizedIntertwining

open GeneralLinear PadicField.TopologicalData Classification Classification.TadicBlockRing
open Classification.TadicBlockBlocks SegmentHeadProduct

universe uF uV

attribute [local instance] TadicBlockRing.ringR

set_option maxHeartbeats 1600000 in
/-- **MW §I.9, Proposition**, for the triples `(δ_l, v_l + a, v_l + b)`: the product of the
irreducible heads `J_l` of `δ_l[v_l + a + k] × ⋯ × δ_l[v_l + a]`, `|v_l| < 1/2`, is
irreducible. -/
theorem segmentHeadProductIrreducible : SegmentHeadProductIrreducibleStatement.{uF, uV} := by
  intro p _ F n C δ v hδ hv a k J hJ
  let T := F.canonicalTopologicalData
  let := T.topology
  set c : ℝ := a + (k : ℝ) / 2
  let S := scaledShape C (k + 1) k.succ_pos
  let d : Fin C.length → SpehDatum.{uF, uV} F T := fun l => headDatum F T (C.positive l) k (δ l)
  let u : ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * C.size l) F.Carrier) :=
    fun l => T.segmentFactor (T.segmentFactor (J l) (-c)) (-(v l))
  have hspeh : ∀ l, (d l).IsSpeh (u l) := fun l =>
    isSpeh_of_isIrreducibleHead F T (C.positive l) k (δ l) (hδ l) (v l) a (J l) (hJ l)
  have hu : ∀ l, (u l).IsIrreducible := fun l => (hspeh l).2.1.1
  have hM : ∀ l, 0 < (k + 1) * C.size l := fun l => Nat.mul_pos k.succ_pos (C.positive l)
  have hvI : ∀ l, v l ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := fun l => by
    have := abs_lt.mp (hv l)
    exact ⟨this.1, this.2⟩
  -- the complementary series `ν^(v_l) u_l × ν^(-v_l) u_l`
  have hπ : ∀ l, (complementaryProduct F T (hM l) (u l) (v l)).IsIrreducible ∧
      IsUnitarizable (complementaryProduct F T (hM l) (u l) (v l)).representation := fun l =>
    complementaryProduct_irreducible_unitarizable F T (C.positive l) k (δ l) (hδ l) (u l)
      (hspeh l) (hM l) (v l) (hvI l)
  -- Bernstein: the product of the complementary series is irreducible
  let D : BlockShape (∑ l, 2 * ((k + 1) * C.size l)) :=
    { length := C.length
      size := fun l => 2 * ((k + 1) * C.size l)
      positive := fun l => Nat.mul_pos two_pos (hM l)
      sum_eq := rfl }
  let π : ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (D.size l) F.Carrier) :=
    fun l => complementaryProduct F T (hM l) (u l) (v l)
  have hPi : ((T.normalizedProductInductionFunctor D).obj π).IsIrreducible :=
    (bernsteinUnitaryProductIrreducibility F T _ D π hπ).1
  -- the blocks
  have hJirr : ∀ l, (T.segmentFactor (J l) (-c)).IsIrreducible := fun l =>
    (SmoothRep.isIrreducible_twist_iff _ (T.isOpen_ker_determinantPowerCharacter _ _)
      (J l)).mpr (hJ l).1
  have hplus : ∀ l, (T.segmentFactor (u l) (v l)).IsIrreducible := fun l =>
    (SmoothRep.isIrreducible_twist_iff _ (T.isOpen_ker_determinantPowerCharacter _ _)
      (u l)).mpr (hu l)
  have hminus : ∀ l, (T.segmentFactor (u l) (-(v l))).IsIrreducible := fun l =>
    (SmoothRep.isIrreducible_twist_iff _ (T.isOpen_ker_determinantPowerCharacter _ _)
      (u l)).mpr (hu l)
  let P' := T.twistedProductInduced S J (fun _ => -c)
  let Q := (T.normalizedProductInductionFunctor S).obj fun l => T.segmentFactor (u l) (-(v l))
  have hP'fl : P'.HasFiniteLength := hasFiniteLength_product F T S _ hJirr
  have hQfl : Q.HasFiniteLength := hasFiniteLength_product F T S _ hminus
  have hclsP' : cls F T P' hP'fl = ∏ l, cls F T (T.segmentFactor (u l) (v l))
      (SmoothRep.hasFiniteLength_of_isIrreducible (hplus l)) := by
    refine (cls_product F T S _ hJirr).trans (Finset.prod_congr rfl fun l _ => ?_)
    exact cls_eq_of_iso F T
      (segmentFactorCancelIso (T := T) (T.segmentFactor (J l) (-c)) (v l)).symm _ _
  have hclsQ : cls F T Q hQfl = ∏ l, cls F T (T.segmentFactor (u l) (-(v l)))
      (SmoothRep.hasFiniteLength_of_isIrreducible (hminus l)) :=
    cls_product F T S _ hminus
  have hclsPi : cls F T ((T.normalizedProductInductionFunctor D).obj π)
      (SmoothRep.hasFiniteLength_of_isIrreducible hPi) =
      ∏ l, (cls F T (T.segmentFactor (u l) (v l))
        (SmoothRep.hasFiniteLength_of_isIrreducible (hplus l)) *
        cls F T (T.segmentFactor (u l) (-(v l)))
          (SmoothRep.hasFiniteLength_of_isIrreducible (hminus l))) := by
    rw [cls_product F T D π fun l => (hπ l).1]
    refine Finset.prod_congr rfl fun l _ => ?_
    exact cls_tadicComplementaryProduct F T (hM l) (u l) (hu l) (v l) _
  have hP' : P'.IsIrreducible := by
    refine isIrreducible_of_cls_mul_eq F T P' hP'fl Q hQfl _ hPi ?_
    rw [hclsP', hclsQ, hclsPi, Finset.prod_mul_distrib]
  -- untwist
  have h0 : (fun i : Fin S.length => -c + (fun _ => (0 : ℝ)) i) = fun _ => -c := by
    funext i
    simp
  have hP'' : (T.twistedProductInduced S J (fun i => -c + (fun _ => (0 : ℝ)) i)).IsIrreducible := by
    rw [h0]
    exact hP'
  have htw : (T.segmentFactor (T.twistedProductInduced S J (fun _ => 0)) (-c)).IsIrreducible :=
    SmoothRep.isIrreducible_of_equiv (twistedProductTranslationEquiv T S J (fun _ => 0) (-c)).symm
      hP''
  have h00 : (T.twistedProductInduced S J (fun _ => 0)).IsIrreducible :=
    (SmoothRep.isIrreducible_twist_iff _ (T.isOpen_ker_determinantPowerCharacter _ _) _).mp htw
  exact SmoothRep.isIrreducible_of_iso
    ((T.normalizedProductInductionFunctor S).mapIso
      (Pi.isoMk fun l => segmentFactorZeroIso F T (J l))) h00

end Langlands.NormalizedIntertwining
