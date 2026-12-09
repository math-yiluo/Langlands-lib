import Langlands.Covering.KazhdanPatterson.KPSegmentSplitJacquet
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation
import Langlands.Covering.KazhdanPatterson.KPOneBlockMetaplecticTensor
import Langlands.Covering.KazhdanPatterson.KPMultisegmentJacquetWords

/-! # The Jacquet module isolating a terminal segment member -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

private abbrev Segment := KPCuspidalSegment.{u, u} hn hA K H c D ε

local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c)
  (D := D) (ε := ε))

/-- The block shape isolating the last member, with a first block for the prefix
when the prefix is nonempty. -/
def KPCuspidalSegment.terminalMemberSplitShape (Δ : Seg) : BlockShape Δ.val.degree :=
  if h : 1 < Δ.val.length then
    Δ.val.splitShape (Δ.val.length - 1) (Δ.val.length - (Δ.val.length - 1))
      (by omega) (by omega) (by omega)
  else
    oneBlock Δ.val.degree Δ.val.degree_pos

variable [NeZero n]

private theorem KPProductCalculus.weakClass_segmentSocle_of_length_eq_one
    (hcalc : KPProductCalculus hn hA K H c D ε) (Δ : Seg) (h : Δ.val.length = 1)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {Z : KPFamilyRep K H c ε D Δ.val.degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    kpWeakClassOf hn K H c D ε Z hZ.isIrreducible = Δ.memberWeakClass 0 := by
  have hr := Δ.rank_eq_degree_of_length_eq_one h
  have hirr := KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1
  have hcast := rankCastRep_isIrreducible K H c ε D hr _ hirr
  have hweak := hcalc.isKPWeaklyEquivalent_of_segmentSocle_of_length_eq_one Δ h hZ
  exact ((kpWeakClassOf_eq_iff hcast hZ.isIrreducible).mpr hweak).symm.trans
    (kpWeakClassOf_eq_of_heq hn K H c D ε hr.symm (heq_rankCastRep K H c ε D hr _) hcast hirr)

set_option maxHeartbeats 100000 in
/-- Given the product calculus, existence of segment socles and a cochain-one
comparison for the terminal split, the normalized Jacquet module of a segment
socle has a genuine tensor presentation with irreducible factors. Its last
factor has the weak class of the last segment member. -/
theorem KPCuspidalSegment.exists_genuineTensor_terminalMemberJacquet
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hExists : ∀ Γ : Seg, ∃ (ω : Subgroup.center (𝒢 Γ.val.degree).Extension →* ℂˣ)
      (Z : KPFamilyRep K H c ε D Γ.val.degree), IsKPSegmentSocle hn hA K H c D ε Γ.val ω Z)
    (Δ : Seg) {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {Z : KPFamilyRep K H c ε D Δ.val.degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z)
    (Q : BlockShape Δ.val.degree) (hQ : 0 < Q.length)
    (hshape : Q = Δ.terminalMemberSplitShape)
    (t : Fin Q.length) (ht : t.val + 1 = Q.length)
    (m : KPShapeComparison (K := K) (H := H) (c := c) Q) (hm : ∀ g, m.cochain g = 1) :
    ∃ (β : ∀ j : Fin Q.length, KPFamilyRep K H c ε D (Q.size j))
      (hβ : ∀ j, letI := (D (Q.size j)).topology; (β j).obj.IsIrreducible)
      (ω' : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ),
      IsGenuineMetaplecticTensorProduct Q n (𝒢 Δ.val.degree) hn (D Δ.val.degree) ε
        (fun j => K (Q.size j)) H c m hA (fun j => D (Q.size j)) hQ β ω'
        ((kpNormalizedJacquet (𝒢 Δ.val.degree) (D Δ.val.degree) hn ε Q).obj Z) ∧
      kpWeakClassOf hn K H c D ε (β t) (hβ t) = Δ.memberWeakClass (Δ.val.length - 1) := by
  classical
  by_cases h : 1 < Δ.val.length
  · let q := Δ.val.length - 1
    have hq : 0 < q := by dsimp [q]; omega
    have hqm : q < Δ.val.length := by dsimp [q]; omega
    let l := Δ.val.length - q
    have hl : 0 < l := Nat.sub_pos_of_lt hqm
    have hsum : q + l = Δ.val.length := Nat.add_sub_cancel' hqm.le
    simp only [KPCuspidalSegment.terminalMemberSplitShape, h, ↓reduceDIte] at hshape
    change Q = Δ.val.splitShape q l hq hl hsum at hshape
    subst Q
    have ht' : t = (1 : Fin 2) :=
      Fin.ext (Nat.add_right_cancel (show t.val + 1 = 1 + 1 from ht))
    subst t
    let Δ₁ := Δ.initial q hq
    let Δ₂ := Δ.terminal q hqm
    let e₁ := hExists Δ₁
    let e₂ := hExists Δ₂
    let ω₁ := e₁.choose
    let ω₂ := e₂.choose
    let Z₁ := e₁.choose_spec.choose
    let Z₂ := e₂.choose_spec.choose
    have hZ₁ := e₁.choose_spec.choose_spec
    have hZ₂ := e₂.choose_spec.choose_spec
    have ha := Nat.mul_pos hq Δ.val.rank_pos
    have hb := Nat.mul_pos hl Δ.val.rank_pos
    have hab := Δ.val.split_degree_add q l hsum
    let β := blockPairFamily (T := KPFamilyRep K H c ε D) ha hb hab Z₁ Z₂
    have hβ := blockPairFamily_isIrreducible (D := D) ha hb hab Z₁ Z₂
      hZ₁.isIrreducible hZ₂.isIrreducible
    refine ⟨β, hβ, ω, ?_, ?_⟩
    · exact Δ.val.split_jacquet_tensor hn hA K H c ε D q l hq hl hsum
        Δ.val.start (Δ.val.start + q) rfl rfl (fun hs B => hcalc.mapData _ hs B)
        hcalc.skew hcalc.radical hcalc.torus Δ.property.1.1 Δ.property.1.2
        Δ.val.exponent Δ.property.2 (Or.inl rfl) ω Z hZ ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ m
    · have h₂ : Δ₂.val.length = 1 := by
        change Δ.val.length - q = 1
        dsimp [q]
        omega
      have hrep : (Δ.val.terminal q hqm).member 0 = Δ.val.member q :=
        (Δ.val.terminal_member q hqm 0).trans (congrArg Δ.val.member (Nat.add_zero q))
      have hmember : Δ₂.memberWeakClass 0 = Δ.memberWeakClass q :=
        kpWeakClassOf_eq_of_eq (hn := hn) (K := K) (H := H) (c := c) (D := D) hrep
          (KPSegment.member_isIrreducible Δ₂.val 0 Δ₂.property.1.1)
          (KPSegment.member_isIrreducible Δ.val q Δ.property.1.1)
      change kpWeakClassOf hn K H c D ε Z₂ hZ₂.isIrreducible = Δ.memberWeakClass q
      exact (hcalc.weakClass_segmentSocle_of_length_eq_one Δ₂ h₂ hZ₂).trans hmember
  · have h₁ : Δ.val.length = 1 := by have := Δ.val.length_pos; omega
    simp only [KPCuspidalSegment.terminalMemberSplitShape, h, ↓reduceDIte] at hshape
    subst Q
    let e := exists_centralCharacter_of_irreducible_genuine (K := K) (H := H) (c := c)
      (D := D) Z hZ.isIrreducible
    refine ⟨fun _ => Z, fun _ => hZ.isIrreducible, e.choose, ?_, ?_⟩
    · exact isGenuineMetaplecticTensorProduct_oneBlockShape Δ.val.degree_pos (K Δ.val.degree) hn
        H c (D Δ.val.degree) ε hA m hm Z hZ.isIrreducible e.choose e.choose_spec
    · have hlast : Δ.val.length - 1 = 0 := by omega
      rw [hlast]
      exact hcalc.weakClass_segmentSocle_of_length_eq_one Δ h₁ hZ

end Langlands.KazhdanPatterson
