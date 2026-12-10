import Langlands.BaseChange.CyclicCenteredSteinberg
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.Classification.SegmentFullJacquetProof
import Langlands.Representation.Classification.SegmentQuotientJacquetFactorsProof
import Langlands.Representation.Derivative.GeneralLinearDerivativeDeterminantTwistProof
import Langlands.Representation.Derivative.OrderedCuspidalProductNondegeneracyProof
import Langlands.Representation.Tensor.ExternalSubquotient
import Langlands.Representation.Tensor.ProductFiltration

/-! # Ordered Jacquet cuts of the centered Steinberg representation -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Classification CategoryTheory Unramified PadicField.TopologicalData
open CyclicCenteredSteinberg (centeredHead centeredInitial centeredHead_isSegmentHead steinberg)
open CyclicRankOneSegmentHead (segment)
open scoped BigOperators

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option maxHeartbeats 800000

private abbrev centeredSegment (d : ℕ) :=
  segment F (centeredInitial.{u, v} F d) d

private abbrev trivialDatum : (T).CuspidalDatum.{max u v, u} :=
  ⟨1, Nat.one_pos, (Correspondence.rankOneSupercuspidalObject F (Unramified.character F 1)).isoClass⟩

private theorem centeredSegment_base (d : ℕ) :
    (centeredSegment.{u, v} F d).base =
      (trivialDatum.{u, v} F).twist (-(((d + 1 : ℕ) : ℝ) - 1) / 2) := by
  rw [neg_div]
  rfl

/-- The mean exponent of the descending cut for a block of size `k`, following
`b` entries of a centered segment of length `m`. -/
def cyclicSteinbergCutExponent (m b k : ℕ) : ℝ :=
  ((m : ℝ) - k) / 2 - b

private theorem centeredCut_eq {d b k : ℕ} (hk : 0 < k) (hcut : b + k ≤ d + 1)
    {Γ : (T).Segment.{max u v, u}} (hl : Γ.length = k)
    (hb : Γ.base = (centeredSegment.{u, v} F d).member (d + 1 - b - k)) :
    Γ = (centeredSegment.{u, v} F (k - 1)).twist (cyclicSteinbergCutExponent (d + 1) b k) := by
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hbase : Γ.base = ((centeredSegment.{u, v} F (k - 1)).twist
      (cyclicSteinbergCutExponent (d + 1) b k)).base := by
    rw [hb]
    change ((centeredSegment.{u, v} F d).base.twist
        (((d + 1 - b - k : ℕ) : ℝ))) =
      (centeredSegment.{u, v} F (k - 1)).base.twist
        (cyclicSteinbergCutExponent (d + 1) b k)
    rw [centeredSegment_base, centeredSegment_base, CuspidalDatum.twist_twist,
      CuspidalDatum.twist_twist, hk', Nat.cast_sub (show k ≤ d + 1 - b by omega),
      Nat.cast_sub (show b ≤ d + 1 by omega)]
    congr 1
    unfold cyclicSteinbergCutExponent
    ring
  have hlength : Γ.length = ((centeredSegment.{u, v} F (k - 1)).twist
      (cyclicSteinbergCutExponent (d + 1) b k)).length := hl.trans hk'.symm
  generalize (centeredSegment.{u, v} F (k - 1)).twist
    (cyclicSteinbergCutExponent (d + 1) b k) = Γ' at hbase hlength ⊢
  cases Γ
  cases Γ'
  cases hbase
  cases hlength
  rfl

private theorem centeredHead_jacquet_nontrivial (d : ℕ) (B : BlockShape ((d + 1) * 1)) :
    Nontrivial (B.JacquetModule (centeredHead.{u, v} F d).representation) := by
  let Δ := centeredSegment.{u, v} F d
  let A := centeredInitial.{u, v} F d
  let J := centeredHead.{u, v} F d
  let U := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  obtain ⟨e⟩ := (segmentFullJacquetFormula.{u, max u v} F T).2 Δ A J rfl
    (centeredHead_isSegmentHead F d).isSegmentQuotient
  have hA : Nontrivial A.obj := SegmentHeadSupport.nontrivial_of_isIrreducible A.property.1
  have hV : Nontrivial (U.JacquetModule J.representation) := by
    let : Nontrivial (FiniteTensor.externalSmoothObject
        ((T).segmentFactorsDown A.obj Δ.length Δ.rank_pos)).obj := by
      change Nontrivial (PiTensorProduct ℂ (fun _ : Fin U.length => A.obj))
      exact FiniteTensor.nontrivial_piTensorProduct (fun _ => hA)
    exact e.toLinearEquiv.toEquiv.nontrivial
  have hcuts : U.cuts = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [BlockShape.cuts_card, Fintype.card_fin]
    change d + 1 - 1 = (d + 1) * 1 - 1
    rw [Nat.mul_one]
  have hN : B.unipotentSubgroup F.Carrier ≤ U.unipotentSubgroup F.Carrier :=
    Aubert.unipotentSubgroup_le_of_cuts_subset
      (show B.cuts ⊆ U.cuts by rw [hcuts]; exact Finset.subset_univ _)
  let ρ := J.representation
  let q := Jacquet.lift ρ (B.unipotentSubgroup F.Carrier)
    (Jacquet.mk ρ (U.unipotentSubgroup F.Carrier))
    (fun n => LinearMap.ext fun x => Jacquet.mk_apply_subgroup ρ
      (U.unipotentSubgroup F.Carrier) ⟨n, hN n.property⟩ x)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ (U.unipotentSubgroup F.Carrier) x
    exact ⟨Jacquet.mk ρ (B.unipotentSubgroup F.Carrier) v, rfl⟩
  let : Nontrivial (Jacquet.Coinvariants ρ (U.unipotentSubgroup F.Carrier)) :=
    (U.jacquetModuleEquiv ρ).symm.toEquiv.nontrivial
  exact (hq.comp (B.jacquetModuleEquiv ρ).toEquiv.surjective).nontrivial

private theorem cutFactor_equiv {Γ Δ : (T).Segment.{max u v, u}} (h : Γ = Δ) {k : ℕ}
    (hΓ : Γ.degree = k) (hΔ : Δ.degree = k)
    (σ : SmoothRep.{0, u, max u v} ℂ (GeneralLinear k F.Carrier))
    (A : SmoothRep.{0, u, max u v} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hσ : (T).IsSegmentQuotient Γ (hΓ.symm ▸ σ)) (hA : (T).IsSegmentHead Δ A) :
    Nonempty (σ.representation.Equiv
      ((Derivative.generalLinearRankCast T hΔ).obj A).representation) := by
  subst Γ
  subst k
  have hhead : (T).IsSegmentHead Δ σ :=
    (segmentWeakQuotientHeadUpgrade F T
      (segmentSpecialConstituentExistence.{u, max u v} F T) Δ σ).mp hσ
  obtain ⟨eσ⟩ := hhead.nonempty_iso_segmentHead
  obtain ⟨eA⟩ := hA.nonempty_iso_segmentHead
  exact ⟨SmoothRep.equivOfIso (eσ ≪≫ eA.symm)⟩

/-- The centered Steinberg model at a positive rank given without a successor. -/
abbrev cyclicSteinbergAtRank (k : ℕ) (hk : 0 < k) :
    SmoothRep.{0, u, max u v} ℂ (GeneralLinear k F.Carrier) :=
  (Derivative.generalLinearRankCast T (Nat.sub_add_cancel hk)).obj (steinberg.{u, v} F (k - 1))

private theorem cutHead_cast_equiv (k : ℕ) (hk : 0 < k) (s : ℝ)
    (h : (k - 1 + 1) * 1 = k) :
    Nonempty (((Derivative.generalLinearRankCast T h).obj
      ((centeredHead.{u, v} F (k - 1)).twist
        ((T).determinantPowerCharacter ((k - 1 + 1) * 1) s)
        ((T).isOpen_ker_determinantPowerCharacter ((k - 1 + 1) * 1) s))).representation.Equiv
        (twist ((T).determinantPowerCharacter k s)
          (cyclicSteinbergAtRank.{u, v} F k hk).representation)) := by
  have hcast : (Derivative.generalLinearRankCast T h).obj (centeredHead.{u, v} F (k - 1)) =
      cyclicSteinbergAtRank.{u, v} F k hk := by
    rw [cyclicSteinbergAtRank, steinberg,
      Derivative.OrderedCuspidalProductNondegeneracy.generalLinearRankCast_comp_obj]
  exact ⟨SmoothRep.equivOfIso
    (((Derivative.DeterminantTwist.generalLinearRankCastTwistIso T s h).app
      (centeredHead.{u, v} F (k - 1))) ≪≫
      (SmoothRep.twistFunctor ((T).determinantPowerCharacter k s)
        ((T).isOpen_ker_determinantPowerCharacter k s)).mapIso (eqToIso hcast))⟩

private theorem centeredHead_jacquetCuts (d m : ℕ) (hm : (d + 1) * 1 = m)
    (B : BlockShape m) :
    Nonempty (((T).normalizedJacquet B
      ((Derivative.generalLinearRankCast T hm).obj (centeredHead.{u, v} F d)).representation).Equiv
      (B.blockTensor (fun i =>
        twist ((T).determinantPowerCharacter (B.size i)
          (cyclicSteinbergCutExponent (d + 1) (∑ j with j < i, B.size j) (B.size i)))
          (cyclicSteinbergAtRank.{u, v} F (B.size i) (B.positive i)).representation))) := by
  subst m
  let Δ := centeredSegment.{u, v} F d
  let J := centeredHead.{u, v} F d
  rcases segmentQuotientJacquetFactors.{u, v} F T Δ J
      (centeredHead_isSegmentHead F d).isSegmentQuotient B with hzero | hfactors
  · let := centeredHead_jacquet_nontrivial F d B
    exact False.elim (not_nontrivial_iff_subsingleton.mpr hzero inferInstance)
  · obtain ⟨k, Γ, hdeg, σ, hk, hsize, _, hlen, hbase, hσ, ⟨E⟩⟩ := hfactors
    have hks : k = B.size := funext fun i => by
      have hi := hsize i
      change B.size i = 1 * k i at hi
      simpa only [one_mul] using hi.symm
    subst k
    have hFactor (i : Fin B.length) :
        Nonempty ((σ i).representation.Equiv
          (twist ((T).determinantPowerCharacter (B.size i)
            (cyclicSteinbergCutExponent (d + 1) (∑ j with j < i, B.size j) (B.size i)))
            (cyclicSteinbergAtRank.{u, v} F (B.size i) (B.positive i)).representation)) := by
      let k := B.size i
      let b := ∑ j : Fin B.length with j < i, B.size j
      let s := cyclicSteinbergCutExponent (d + 1) b k
      have hcut : b + k ≤ d + 1 := by
        have hle := Finset.sum_le_sum_of_subset (f := B.size)
          (Finset.subset_univ (insert i (Finset.univ.filter (· < i))))
        rw [Finset.sum_insert (by simp), B.sum_eq] at hle
        calc
          b + k = k + b := Nat.add_comm _ _
          _ ≤ (d + 1) * 1 := hle
          _ = d + 1 := Nat.mul_one _
      have hΓ := centeredCut_eq F (B.positive i) hcut (hlen i) (hbase i)
      have hΔ : (k - 1 + 1) * 1 = k := by rw [Nat.mul_one, Nat.sub_add_cancel (B.positive i)]
      have hA := ((segmentConstituentRealTwistCompatibility.{u, max u v} F T
        (centeredSegment.{u, v} F (k - 1)) s (centeredHead.{u, v} F (k - 1))).2.1).mp
        (centeredHead_isSegmentHead F (k - 1))
      obtain ⟨e⟩ := cutFactor_equiv F hΓ (hdeg i) hΔ (σ i) _ (hσ i) hA
      obtain ⟨e'⟩ := cutHead_cast_equiv F k (B.positive i) s hΔ
      exact ⟨e.trans e'⟩
    exact ⟨E.trans (FiniteTensorFiltration.externalCongr (fun i => (hFactor i).some))⟩

/-- The normalized Jacquet module of a centered Steinberg row is the tensor
product of the centered Steinberg representations at the block ranks with
the determinant powers given by the ordered cut exponents. -/
def CyclicJacquetSteinbergCutsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (d : ℕ) (B : BlockShape (d + 1)),
    Nonempty (((T).normalizedJacquet B (steinberg.{u, v} F d).representation).Equiv
      (B.blockTensor (fun i =>
        twist ((T).determinantPowerCharacter (B.size i)
          (cyclicSteinbergCutExponent (d + 1) (∑ j with j < i, B.size j) (B.size i)))
          (cyclicSteinbergAtRank.{u, v} F (B.size i) (B.positive i)).representation)))

theorem cyclicJacquetSteinbergCuts : CyclicJacquetSteinbergCutsStatement.{u, v} := by
  intro p hp F d B
  exact centeredHead_jacquetCuts F d (d + 1) (Nat.mul_one _) B

end Langlands.BaseChange
