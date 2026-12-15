import Langlands.Representation.RealReductive.InducedCartanCharacterProof
import Langlands.Representation.RealReductive.CartanLeviWeylRepresentatives
import Langlands.Representation.RealReductive.CartanConjugationParameters
import Langlands.Representation.RealReductive.RealCartanInverseCayleyInduction
import Langlands.Representation.RealReductive.RealCartanRootReflection
import Langlands.Representation.RealReductive.SplitTracePositivity

/-! # The two Levi classes on the split side of an inverse Cayley transform -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Langlands.RealReductive Classical

namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "H" => (P.coroot : R.lieAlgebra)
local notation "w" => P.reflectionRepresentative
local notation "L" => Q.leviSubgroup

private theorem coroot_val_ne : (H : A) ≠ 0 := by
  intro hz
  have hc : P.coroot = 0 := Subtype.ext (Subtype.ext hz)
  simpa [hc] using P.coroot_value

include ht hQ in
/-- With compact inverse Cayley Cartan the attaching split component is a line. -/
theorem splitPart_eq_corootSpan_of_compact :
    Q.splitPart = Submodule.span ℝ ({(H : A)} : Set A) := by
  have he : (P.inverseCayleyCartan hh.1).toSubmodule ⊓ R.pSpace = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hX
    exact (Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint) _ (ht.2 hX.1) hX.2
  have hd := P.finrank_inverseCayleyCartan_splitPart hh
  rw [he, finrank_bot, zero_add] at hd
  have hle : Submodule.span ℝ ({(H : A)} : Set A) ≤ Q.splitPart :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (P.corootInSplitPart Q hQ).property
  apply (Submodule.eq_of_le_of_finrank_le hle _).symm
  rw [hQ, Submodule.finrank_map_subtype_eq, finrank_span_singleton P.coroot_val_ne]
  exact hd.ge

include ht hQ in
theorem mem_levi_iff_adjoint_coroot (g : G) : g ∈ L ↔ R.adjoint g H = H := by
  rw [Q.mem_leviSubgroup]
  constructor
  · intro hg
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← R.ad_apply]
    exact hg _ (P.corootInSplitPart Q hQ).property
  intro hg X hX
  rw [P.splitPart_eq_corootSpan_of_compact hh ht Q hQ, Submodule.mem_span_singleton] at hX
  obtain ⟨r,rfl⟩ := hX
  rw [map_smul, R.ad_apply, ← R.coe_adjoint_apply, hg]

private theorem reflect_coroot : R.adjoint w H = -H := by
  rw [P.adjoint_reflectionRepresentative, P.coroot_value]
  norm_num [two_smul]

private theorem inv_reflect_coroot : R.adjoint w⁻¹ H = -H := by
  apply (R.adjoint w).injective
  rw [R.adjoint_adjoint_inv, map_neg, P.reflect_coroot, neg_neg]

include ht hQ in
theorem reflectionRepresentative_notMem_levi : w ∉ L := by
  rw [P.mem_levi_iff_adjoint_coroot hh ht Q hQ, P.reflect_coroot]
  intro he
  have hz : (2 : ℝ) • H = 0 := by rw [two_smul, ← sub_neg_eq_add, he, sub_self]
  exact P.coroot_val_ne (congrArg Subtype.val ((smul_eq_zero.mp hz).resolve_left two_ne_zero))

include ht hQ in
set_option maxHeartbeats 1000000 in
/-- Every conjugator of a regular Cartan element into the Levi fixes or reverses
its split coroot, hence belongs to one of two left Levi cosets. -/
theorem mem_levi_or_mul_reflection_inv_mem (hR : R.IsConnectedRealPoints)
    (b : R.cartanSubgroup h) (hb : R.IsRegular (b : G)) (g : G)
    (hg : g * (b : G) * g⁻¹ ∈ L) : g ∈ L ∨ g * w⁻¹ ∈ L := by
  have hfix := (P.mem_levi_iff_adjoint_coroot hh ht Q hQ _).mp hg
  have hy : R.adjoint g⁻¹ H ∈ h := by
    apply (R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hb hh.1 b.property).ge
    apply R.mem_fixedSubalgebra.mpr
    apply (R.adjoint g).injective
    rw [R.adjoint_adjoint_inv]
    simpa only [map_mul, LinearEquiv.mul_apply] using hfix
  have hp := adjoint_mem_pSpace_of_mem_thetaStableCartan hh
    (R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot)) hy
  have hmem : (R.adjoint g⁻¹ H : A) ∈ Q.splitPart := by
    rw [hQ]
    exact ⟨_,⟨hy,hp⟩,rfl⟩
  rw [P.splitPart_eq_corootSpan_of_compact hh ht Q hQ, Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hr' : r • H = R.adjoint g⁻¹ H := Subtype.ext hr
  have he := R.traceForm_adjoint g⁻¹ H H
  rw [← hr, traceForm_smul_left, traceForm_comm (H : A), traceForm_smul_left, ← mul_assoc] at he
  have hn := (Q.traceForm_self_pos_of_mem (P.corootInSplitPart Q hQ).property P.coroot_val_ne).ne'
  have hs : r ^ 2 = 1 := mul_right_cancel₀ hn (by rw [sq, one_mul]; exact he)
  have he' := congrArg (R.adjoint g) hr'
  rw [R.adjoint_adjoint_inv] at he'
  rcases sq_eq_one_iff.mp hs with e | e
  · left
    rw [P.mem_levi_iff_adjoint_coroot hh ht Q hQ]
    rwa [e, one_smul] at he'
  · right
    rw [P.mem_levi_iff_adjoint_coroot hh ht Q hQ, map_mul, LinearEquiv.mul_apply, P.inv_reflect_coroot]
    rwa [e, neg_one_smul] at he'

/-- The original element of the attaching Cartan, viewed in the Levi. -/
def splitLeviPoint (b : R.cartanSubgroup h) : L :=
  ⟨b, cartanSubgroup_mem_leviSubgroup hQ b⟩

include ht hQ in
theorem reflection_conj_mem_levi (b : R.cartanSubgroup h) : w * (b : G) * w⁻¹ ∈ L := by
  rw [P.mem_levi_iff_adjoint_coroot hh ht Q hQ, map_mul, map_mul,
    LinearEquiv.mul_apply, LinearEquiv.mul_apply, P.inv_reflect_coroot, map_neg,
    R.mem_cartanSubgroup.mp b.property _ P.coroot.property, map_neg, P.reflect_coroot, neg_neg]

/-- The real root reflection of the attaching Cartan element, viewed in the Levi. -/
def reflectedLeviPoint (b : R.cartanSubgroup h) : L :=
  ⟨_, P.reflection_conj_mem_levi hh ht Q hQ b⟩

local notation "x" => splitLeviPoint Q hQ
local notation "y" => P.reflectedLeviPoint hh ht Q hQ

include ht hQ in
theorem reflectedLeviPoint_ne_conj [ConnectedSpace G] (b : R.cartanSubgroup h)
    (hc : Subgroup.centralizer {(b : R.zeroGroup)} ≤ R.cartanSubgroup h) (m : L) :
    (y b : G) ≠ (m : G) * (b : G) * (m : G)⁻¹ := by
  intro e
  change w * (b : G) * w⁻¹ = _ at e
  let a : R.zeroGroup := ⟨(m : G)⁻¹ * w, by rw [R.zeroGroup_eq_top_of_isCompactCartan ht]; trivial⟩
  have he : a * (b : R.zeroGroup) * a⁻¹ = b := by
    apply Subtype.ext
    change (m : G)⁻¹ * w * (b : G) * ((m : G)⁻¹ * w)⁻¹ = (b : G)
    calc
      _ = (m : G)⁻¹ * (w * (b : G) * w⁻¹) * (m : G) := by group
      _ = (b : G) := by rw [e]; group
  have ha := hc (Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp he))
  have hm := (L).mul_mem m.property (cartanSubgroup_mem_leviSubgroup hQ ⟨a,ha⟩)
  change (m : G) * ((m : G)⁻¹ * w) ∈ L at hm
  rw [mul_inv_cancel_left] at hm
  exact P.reflectionRepresentative_notMem_levi hh ht Q hQ hm

include ht hQ in
set_option maxHeartbeats 1500000 in
theorem isLeviClassRepresentatives_pair [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
    (b : R.cartanSubgroup h) (hb : R.IsRegular (b : G))
    (hc : Subgroup.centralizer {(b : R.zeroGroup)} ≤ R.cartanSubgroup h) :
    Q.IsLeviClassRepresentatives (b : R.zeroGroup) {x b, y b} := by
  constructor
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨1, by simp [splitLeviPoint]⟩
    · obtain rfl := Finset.mem_singleton.mp hz
      exact ⟨⟨w, R.maximalCompact_le_zeroGroup P.reflectionRepresentative_mem_maximalCompact⟩, rfl⟩
  intro g hg
  let c := (g : G) * (b : G) * (g : G)⁻¹
  have hdis (m n : L) (hm : (b : G) = (m : G) * c * (m : G)⁻¹)
      (hn : (y b : G) = (n : G) * c * (n : G)⁻¹) : False := by
    apply P.reflectedLeviPoint_ne_conj hh ht Q hQ b hc (n * m⁻¹)
    exact hn.trans (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [hm]; group)
  rcases P.mem_levi_or_mul_reflection_inv_mem hh ht Q hQ hR b hb g hg with hg'|hg'
  · let m : L := ⟨(g : G)⁻¹, (L).inv_mem hg'⟩
    have hm : (b : G) = (m : G) * c * (m : G)⁻¹ := by dsimp [m,c]; group
    refine ⟨x b, ⟨Finset.mem_insert_self _ _,m,hm⟩, ?_⟩
    rintro z ⟨hz,n,hn⟩
    rcases Finset.mem_insert.mp hz with e|e
    · exact e
    · obtain rfl := Finset.mem_singleton.mp e
      exact (hdis m n hm hn).elim
  · let n : L := ⟨_, (L).inv_mem hg'⟩
    have hn : (y b : G) = (n : G) * c * (n : G)⁻¹ := by
      change w * (b : G) * w⁻¹ = ((g : G) * w⁻¹)⁻¹ * ((g : G) * (b : G) * (g : G)⁻¹) * _
      dsimp [n]
      group
    refine ⟨y b, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),n,hn⟩, ?_⟩
    rintro z ⟨hz,m,hm⟩
    rcases Finset.mem_insert.mp hz with rfl|e
    · exact (hdis m n hm hn).elim
    · exact Finset.mem_singleton.mp e

include ht hQ in
set_option maxHeartbeats 1300000 in
/-- On the attaching Cartan the normalized induced character is the sum of the
original inducing term and its real root reflection, almost everywhere on the
regular set. -/
theorem ae_inducedCartanCharacter_pair [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
    {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup} {ν : Q.ComplexDual}
    (hd : Q.IsBasicData δ ν) (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
    {χM : Q.zeroLevi.splitComponent →* ℂˣ} {Θδ : Q.zeroLevi.zeroGroup → ℂ}
    (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ)
    {χ : R.splitComponent →* ℂˣ}
    (hχ : ∀ (a : R.splitComponent) (v : (Q.normalizedInduction δ ν).Space),
      (Q.normalizedInduction δ ν).action (a : G) v = (↑((χ a)⁻¹) : ℂ) • v)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ ν) χ μ Θ)
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] :
    ∀ᵐ b : R.cartanSubgroup h ∂μH, R.IsRegular (b : G) →
      (Real.sqrt |R.weylDiscriminant (b : G)| : ℂ) * Θ b =
        Q.inducingCharacterTerm Θδ ν (x b) + Q.inducingCharacterTerm Θδ ν (y b) := by
  have he := (inducedCartanCharacter R hR Q δ ν hd μM inferInstance χM Θδ hδ χ hχ μ
    inferInstance Θ hΘ).2 h hh (fun a ha => cartanSubgroup_mem_leviSubgroup hQ ⟨a,ha⟩) μH inferInstance
  filter_upwards [he, R.ae_centralizer_le_cartanSubgroup hR hh.1 μH] with b hb hc
  intro hr
  have hn : x b ≠ y b := by
    intro eq
    apply P.reflectedLeviPoint_ne_conj hh ht Q hQ b hc 1
    rw [← eq, Subgroup.coe_one, one_mul, inv_one, mul_one]
    rfl
  rw [(hb hr).2 _ (P.isLeviClassRepresentatives_pair hh ht Q hQ hR b hr hc),
    Finset.sum_pair hn]

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
