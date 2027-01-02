import Langlands.Representation.RealReductive.CayleyReflectionCharacter

/-! # Counting the split Weyl actions of reflection products -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ} {S : ParabolicPair R}
set_option maxHeartbeats 2000000

namespace RelativeCorootFamily

theorem reflectionForm_surjective : Function.Surjective (reflectionForm (n := n)) := by
  intro L
  let I := Finset.univ.filter fun i : Fin n => L (Pi.single i 1) ≠ 0
  have he (i : Fin n) : reflectionForm I (Pi.single i 1) = L (Pi.single i 1) := by
    have bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases bit (L (Pi.single i 1)) with h|h <;> simp [reflectionForm_single,I,h]
  refine ⟨I,LinearMap.ext fun x => ?_⟩
  have hx : x = ∑ i, x i • (Pi.single i 1 : Fin n → ZMod 2) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hx,map_sum]
  conv_rhs => rw [hx,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,he]

variable (F : S.RelativeCorootFamily n)

theorem reflectionRepresentative_mem_weylNormalizer (i : Fin n) :
    (F.C i).reflectionRepresentative ∈ S.weylNormalizer := by
  let C := F.C i
  let w := C.reflectionRepresentative
  refine ⟨C.reflectionRepresentative_mem_maximalCompact,fun X hX => ?_⟩
  let Y := S.splitInCartan F.hS ⟨X,hX⟩
  have he (Z : F.h) : R.adjoint w (Z : R.lieAlgebra) = (C.realCartanReflection Z : R.lieAlgebra) :=
    C.adjoint_reflectionRepresentative Z
  have hm : ((C.realCartanReflection Y : R.lieAlgebra) : A) ∈ S.splitPart :=
    S.splitPart.sub_mem hX (S.splitPart.smul_mem _ (C.corootInSplitPart S F.hS).property)
  have hi := R.adjoint_inv_adjoint w (C.realCartanReflection Y)
  rw [he,C.realCartanReflection_involutive] at hi
  rw [R.ad_apply,R.ad_apply]
  change ((R.adjoint w (Y : R.lieAlgebra) : R.lieAlgebra) : A) ∈ S.splitPart ∧
    ((R.adjoint w⁻¹ (Y : R.lieAlgebra) : R.lieAlgebra) : A) ∈ S.splitPart
  rw [he,hi]
  exact ⟨hm,hm⟩

theorem exists_actsByCorootReflections (I : Finset (Fin n)) :
    ∃ g : S.weylNormalizer, F.ActsByCorootReflections I (g : G) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by constructor <;> intros <;> simp⟩
  | @insert i I hi ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨g * ⟨_,F.reflectionRepresentative_mem_weylNormalizer i⟩,?_,?_⟩
    · intro Z hZ
      rw [Subgroup.coe_mul,map_mul,LinearEquiv.mul_apply,(F.C i).adjoint_reflectionRepresentative,
        hZ i,zero_smul,sub_zero,hg.1 Z hZ]
    · intro j
      rw [Subgroup.coe_mul,map_mul,LinearEquiv.mul_apply,(F.C i).adjoint_reflectionRepresentative,
        map_sub,map_smul,hg.2 i,hg.2 j]
      by_cases hj : i = j
      · subst j
        rw [(F.C i).coroot_value]
        norm_num [hi,two_smul]
      · simp [F.root_coroot_eq_zero hj,Ne.symm hj]

theorem weylAction_eq_iff_support_eq {I J : Finset (Fin n)} {g k : S.weylNormalizer}
    (hg : F.ActsByCorootReflections I (g : G)) (hk : F.ActsByCorootReflections J (k : G)) :
    S.weylAction g⁻¹ = S.weylAction k⁻¹ ↔ I = J := by
  have he (x : S.weylNormalizer) (H : S.splitPart) : (S.weylAction x⁻¹ H : A) =
      ((R.adjoint (x : G) (S.splitInCartan F.hS H : R.lieAlgebra) : R.lieAlgebra) : A) := by
    rw [S.coe_weylAction,Subgroup.coe_inv,inv_inv,R.ad_apply]; rfl
  constructor
  · intro h
    ext i
    have hsame := congrArg (fun f : Module.End ℝ S.splitPart =>
      (f ((F.C i).corootInSplitPart S F.hS) : A)) h
    rw [he,he] at hsame
    have hh : R.adjoint (g : G) ((F.C i).coroot : R.lieAlgebra) =
        R.adjoint (k : G) ((F.C i).coroot : R.lieAlgebra) := Subtype.ext hsame
    rw [hg.2,hk.2] at hh
    have hn : -((F.C i).coroot : R.lieAlgebra) ≠ ((F.C i).coroot : R.lieAlgebra) := by
      intro e
      have hc : -(F.C i).coroot = (F.C i).coroot := Subtype.ext e
      have hx := congrArg Complex.re (congrArg (F.α i) hc)
      rw [map_neg,Complex.neg_re,(F.C i).coroot_value] at hx
      norm_num at hx
    by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp_all only [ite_eq_left,ite_eq_right,
      Ne.symm hn,not_false_eq_true,iff_self]
  · rintro rfl
    apply LinearMap.ext
    intro H
    apply Subtype.ext
    rw [he,he,hg.eq_on_cartan F hk]

/-- Distinct split Weyl actions realized by character-preserving products of
reflections at roots meeting the parity test. -/
def reflectionActions (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)
    (χ : R.cartanCompactPart F.h →* ℂˣ) : Set (Module.End ℝ S.splitPart) :=
  {a | ∃ g : S.weylNormalizer, S.weylAction g⁻¹ = a ∧ F.PreservesCompactCharacter χ g ∧
    ∃ I, F.ActsByCorootReflections I g ∧ ∀ i ∈ I, F.HasParityAt ρ i}

theorem card_reflectionActions (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)
    (χ : R.cartanCompactPart F.h →* ℂˣ) (hR : R.IsConnectedRealPoints)
    (ho : ∀ i, χ (F.C i).cartanCorootSign = -1) :
    Nat.card (F.reflectionActions ρ χ) = Nat.card (F.parityDual ρ) := by
  have hex (a : F.reflectionActions ρ χ) : ∃ I : Finset (Fin n),
      reflectionForm I ∈ F.parityDual ρ ∧ ∃ g : S.weylNormalizer,
        S.weylAction g⁻¹ = a.val ∧ F.ActsByCorootReflections I g := by
    obtain ⟨g,he,hp,I,hg,hv⟩ := a.property
    exact ⟨I,hg.mem_parityDual hR (R.maximalCompact_le_zeroGroup g.property.1)
      (fun i _ => ho i) hp hv,g,he,hg⟩
  choose I hm hw using hex
  let f := fun a : F.reflectionActions ρ χ => (⟨reflectionForm (I a),hm a⟩ : F.parityDual ρ)
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro a b he
    obtain ⟨g,ha,hg⟩ := hw a
    obtain ⟨k,hb,hk⟩ := hw b
    exact Subtype.ext (ha.symm.trans (((F.weylAction_eq_iff_support_eq hg hk).mpr
      (reflectionForm_injective (congrArg Subtype.val he))).trans hb))
  · rintro ⟨L,hL⟩
    obtain ⟨J,rfl⟩ := reflectionForm_surjective L
    obtain ⟨g,hg⟩ := F.exists_actsByCorootReflections J
    have hp := (hg.preserves_iff hR (R.maximalCompact_le_zeroGroup g.property.1)
      (fun i _ => ho i)).mpr hL.1
    have hv (i) (hi : i ∈ J) : F.HasParityAt ρ i := by
      by_contra h
      have hx := hL.2 i h
      simp [reflectionForm_single,hi] at hx
    let a : F.reflectionActions ρ χ := ⟨_,g,rfl,hp,J,hg,hv⟩
    obtain ⟨k,hk,ha⟩ := hw a
    exact ⟨a,Subtype.ext (congrArg reflectionForm ((F.weylAction_eq_iff_support_eq ha hg).mp hk))⟩

end RelativeCorootFamily

namespace SeriesCartan
variable {ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup} (T : S.SeriesCartan ρ)
  {χ : R.cartanCompactPart T.h →* ℂˣ} {U : Set S.splitPart}

theorem odd_vanishingFamily (ho : IsOddOn χ (T.testVectors U)) :
    ∀ i, χ ((T.vanishingFamily U (ho.even T.hh)).C i).cartanCorootSign = -1 := by
  intro i
  exact (ho _ (T.rootNumbering U i).property.1 (T.rootNumbering U i).property.2.1).2
    (T.vanishingTriple U (ho.even T.hh) i)

/-- A bound by split actions suffices for the transformed Hilbert decomposition. -/
theorem hasCayleyDecomposition_of_reflectionActions (ν : S.ComplexDual)
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (hm : S.imaginaryTraceDual ν ∈ U)
    (ho : IsOddOn χ (T.testVectors U))
    (hb : Module.finrank ℂ (S.normalizedInduction ρ ν).commutant ≤
      Nat.card ((T.vanishingFamily U (ho.even T.hh)).reflectionActions ρ χ)) :
    S.HasCayleyDecomposition ρ ν := by
  exact T.hasCayleyDecomposition_of_vanishingFamily ν hR hd hν U hm (ho.even T.hh)
    (hb.trans_eq ((T.vanishingFamily U (ho.even T.hh)).card_reflectionActions ρ χ hR
      (T.odd_vanishingFamily ho)))

end SeriesCartan
end Langlands.RealReductive.ParabolicPair
