import Langlands.Ngo.Counting.FixedMassProof
import Langlands.Ngo.Counting.OrbitalMass
import Langlands.Endoscopy.Weighted.LocalChamberCells

/-! # Individual double cosets in a Frobenius twist class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory MeasureTheory MulAction Langlands.Ngo.Counting
open ActionOrbital QuotientIntegration
open private Langlands.Ngo.Counting.atTwist Langlands.Ngo.Counting.reduceTwist
  Langlands.Ngo.Counting.mkArrow Langlands.Ngo.Counting.liftArrow Langlands.Ngo.Counting.autoCard
  from Langlands.Ngo.Counting.FixedMassProof
open private Langlands.Endoscopy.ActionOrbital.relIndex_pos_and_volume_ratio from
  Langlands.Endoscopy.ActionOrbitalProof
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

namespace FixedCell
variable {P M : Type*} [Group P] [MulAction P M] {σ : P ≃* P} {τ : M ≃ M}
  (he : ∀ h m, τ (h • m) = σ h • τ m) (p : P)
  {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  (x : X) (K : OpenSubgroup G) (U : Set X)

local notation "H" => stabilizer G x
local notation "K₀" => K.toSubgroup

/-- Double cosets in the support of the unit test, indexed as for the local chamber cells. -/
abbrev Index := HeightBlock.CosetsIn (H) K (orbitFunction G x id ⁻¹' U)

section
variable [MeasurableSpace (LeftQuotient (stabilizer G x))] (ν : Measure (LeftQuotient (stabilizer G x))) (V : ℝ)

/-- A representative per cell, with the contribution before summing over the cells. -/
structure Representatives where
  rep : Index x K U → TwistedGroupoid σ τ he
  twist : ∀ i, (rep i).back.twist = p
  cover : ∀ y, twistClass σ τ he p y → ∃ i, Nonempty (y ⟶ rep i)
  separate : ∀ i j, (rep i ⟶ rep j) → i = j
  positive : ∀ i, 0 < Nat.card (rep i ⟶ rep i)
  mass : ∀ i, (1 : ℂ) / Nat.card (rep i ⟶ rep i) =
    (V : ℂ) * ν.real (compactOpenDoubleCoset (H) K i.val)

end

variable {p x K U}

private theorem move {a b : G} :
    DoubleCoset.mk (H) (K₀) a = DoubleCoset.mk (H) (K₀) b ↔
      ∃ h : (H), h.val • (QuotientGroup.mk a : G ⧸ (K₀)) = QuotientGroup.mk b := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨h,hh,k,hk,rfl⟩
    refine ⟨⟨h,hh⟩, QuotientGroup.eq.mpr ?_⟩
    change (h * a)⁻¹ * (h * a * k) ∈ K
    rwa [inv_mul_cancel_left]
  · rintro ⟨h, ha⟩
    exact ⟨h.val,h.property, (h.val * a)⁻¹ * b, QuotientGroup.eq.mp ha, by group⟩

private theorem mem_iff {a b : G} :
    (Quotient.mk _ a : LeftQuotient (H)) ∈ cosetImage (H) (K₀) b ↔
      DoubleCoset.mk (H) (K₀) a = DoubleCoset.mk (H) (K₀) b := by
  rw [mem_cosetImage_iff, move]
  exact exists_congr fun h => ⟨fun ha => (QuotientGroup.eq.mpr ha).symm,
    fun ha => QuotientGroup.eq.mp ha.symm⟩

private theorem integral {S : Finset G} (hS : IsUnitTransversal G x (K₀) U S)
    (g : G) (hg : g⁻¹ • x ∈ U) : (DoubleCoset.mk (H) (K₀) g).out⁻¹ • x ∈ U := by
  obtain ⟨s,hs,h⟩ := (hS.2 g).mp hg
  exact (hS.2 _).mpr ⟨s,hs,mem_iff.mpr ((DoubleCoset.out_eq' _).trans (mem_iff.mp h))⟩

variable (e : FixedTwist p τ ≃ ↥(TwistedCoset.locus K.toSubgroup x U))

private def point (i : Index x K U) : FixedTwist p τ :=
  e.symm ⟨QuotientGroup.mk i.val.out, i.val.out, rfl, i.property⟩

private theorem point_eq (i : Index x K U) :
    (e (point e i)).val = QuotientGroup.mk i.val.out := by
  rw [point, e.apply_symm_apply]

variable {ρ : stabilizer G x →* P}
  (hr : ∀ h : P, h ∈ ρ.range ↔ h * p * (σ h)⁻¹ = p)
  (heq : ∀ (a : stabilizer G x) (m n : FixedTwist p τ), ρ a • m.val = n.val ↔
    a.val • (e m).val = (e n).val)

include hr heq in
private theorem cover {S : Finset G} (hS : IsUnitTransversal G x (K₀) U S)
    (y : TwistedGroupoid σ τ he) (hy : twistClass σ τ he p y) :
    ∃ i : Index x K U, Nonempty (y ⟶ (Langlands.Ngo.Counting.atTwist he (point e i)).obj) := by
  obtain ⟨n,⟨f⟩⟩ := Langlands.Ngo.Counting.reduceTwist (⟨y,hy⟩ : (twistClass σ τ he p).FullSubcategory)
  obtain ⟨g,hg,hU⟩ := (e n).property
  let i : Index x K U := ⟨DoubleCoset.mk (H) (K₀) g, integral hS g hU⟩
  obtain ⟨a,ha⟩ := (move (x := x) (K := K)).mp (DoubleCoset.out_eq' i.val).symm
  have ht : a.val • (e n).val = (e (point e i)).val := by rw [← hg,point_eq]; exact ha
  obtain ⟨v,_⟩ := Langlands.Ngo.Counting.mkArrow he hr heq a n _ ht
  exact ⟨i, ⟨f.hom ≫ v.hom⟩⟩

include hr heq in
private theorem separate (i j : Index x K U)
    (f : (Langlands.Ngo.Counting.atTwist he (point e i)).obj ⟶ (Langlands.Ngo.Counting.atTwist he (point e j)).obj) : i = j := by
  obtain ⟨a,_,ha⟩ := Langlands.Ngo.Counting.liftArrow hr heq (m := point e i) (n := point e j)
    (he := he) (ObjectProperty.homMk f)
  rw [point_eq, point_eq] at ha
  have h := (move (x := x) (K := K) (a := i.val.out) (b := j.val.out)).mpr ⟨a,ha⟩
  rw [DoubleCoset.out_eq', DoubleCoset.out_eq'] at h
  exact Subtype.ext h

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (LeftQuotient (stabilizer G x))] {ν : Measure (LeftQuotient (stabilizer G x))} {V : ℝ}

/-- Refine the local orbital model to a cardinality formula at each integral double coset. -/
theorem nonempty (dg : Measure G) [dg.IsHaarMeasure] (hk : dg (K : Set G) = 1)
    (hK : IsCompact (K : Set G)) (hm : IsOrbitalModel σ τ p x (K₀) U dg V ν) :
    Nonempty (Representatives he p x K U ν V) := by
  obtain ⟨hH,⟨S,hS⟩,hb,dt,hright,hdt,hν,ρ,hopen,_,hv,hr,e,heq⟩ := hm
  let : LocallyCompactSpace (H) := hH.locallyCompactSpace
  have : SecondCountableTopology (H) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace (H) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (H) := inferInstance
  have : dt.Regular := inferInstance
  let r := fun i : Index x K U => (Langlands.Ngo.Counting.atTwist he (point e i)).obj
  have calc_mass (i : Index x K U) : 0 < Nat.card (r i ⟶ r i) ∧
      (1 : ℂ) / Nat.card (r i ⟶ r i) = (V : ℂ) * ν.real (compactOpenDoubleCoset (H) K i.val) := by
    obtain ⟨hle,hcard⟩ := Langlands.Ngo.Counting.autoCard he hr heq (point e i) _ (point_eq e i)
    have horder : Nat.card (r i ⟶ r i) = ρ.ker.relIndex (cosetStabilizer G (H) (K₀) i.val.out) :=
      (Nat.card_congr (twistClass σ τ he p).fullyFaithfulι.homEquiv.symm).trans hcard
    obtain ⟨hp,hvol⟩ := Langlands.Endoscopy.ActionOrbital.relIndex_pos_and_volume_ratio dt hH K.isOpen hK ρ.ker hopen _ hle
    have hv' := IsCompatible.measure_compactOpenDoubleCoset (H) dg dt hH K hK ν hν i.val.out
    rw [DoubleCoset.out_eq', hk, one_div] at hv'
    rw [horder, one_div, measureReal_def, hv', ENNReal.toReal_inv, Complex.ofReal_inv, ← hv]
    exact ⟨hp,hvol.symm⟩
  exact ⟨⟨r,fun _ => rfl,cover he e hr heq hS,separate he e hr heq,
    fun i => (calc_mass i).1,fun i => (calc_mass i).2⟩⟩

end FixedCell
end Langlands.Endoscopy.Weighted
