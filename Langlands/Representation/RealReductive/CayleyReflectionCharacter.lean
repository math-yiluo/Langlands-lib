import Langlands.Representation.RealReductive.CayleyOddCharacter
import Langlands.Representation.RealReductive.CayleyParityDual

/-! # Reflection products and the sign annihilator -/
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

/-- The binary form associated to a set of reflection indices. -/
def reflectionForm (I : Finset (Fin n)) : Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun s := ∑ i ∈ I, s i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem reflectionForm_single (I : Finset (Fin n)) (j : Fin n) :
    reflectionForm I (Pi.single j 1) = if j ∈ I then 1 else 0 := by
  change ∑ i ∈ I, (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) i = _
  simp [Pi.single_apply]

theorem reflectionForm_injective : Function.Injective (reflectionForm (n := n)) := by
  intro I J he
  ext i
  have hx := congrArg (fun L : Module.Dual (ZMod 2) (Fin n → ZMod 2) => L (Pi.single i 1)) he
  simp only [reflectionForm_single] at hx
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp_all

variable (F : S.RelativeCorootFamily n)

/-- The action on the original Cartan of the product of reflections with indices in `I`. -/
def ActsByCorootReflections (I : Finset (Fin n)) (g : G) : Prop :=
  (∀ Z : F.h, (∀ j, (F.α j Z).re = 0) → R.adjoint g (Z : R.lieAlgebra) = Z) ∧
    ∀ j, R.adjoint g ((F.C j).coroot : R.lieAlgebra) =
      if j ∈ I then -((F.C j).coroot : R.lieAlgebra) else ((F.C j).coroot : R.lieAlgebra)

theorem ActsByCorootReflections.eq_on_cartan {I : Finset (Fin n)} {g k : G}
    (hg : F.ActsByCorootReflections I g) (hk : F.ActsByCorootReflections I k) (Y : F.h) :
    R.adjoint g (Y : R.lieAlgebra) = R.adjoint k (Y : R.lieAlgebra) := by
  obtain ⟨Z,hZ,r,he⟩ := F.exists_kernel_add_coroots Y
  rw [he,map_add,map_add,hg.1 Z hZ,hk.1 Z hZ,map_sum,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,hg.2 j,hk.2 j]

theorem ActsByCorootReflections.remove {i : Fin n} {I : Finset (Fin n)} {g : G}
    (hg : F.ActsByCorootReflections (insert i I) g) (hi : i ∉ I) :
    F.ActsByCorootReflections I (g * (F.C i).reflectionRepresentative⁻¹) := by
  let w := (F.C i).reflectionRepresentative
  have he (X : R.lieAlgebra) : R.adjoint (g * w⁻¹) (R.adjoint w X) = R.adjoint g X := by
    rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right]
  constructor
  · intro Z hZ
    have h := he Z
    unfold w at h
    rw [(F.C i).adjoint_reflectionRepresentative,hZ i,zero_smul,sub_zero,hg.1 Z hZ] at h
    exact h
  · intro j
    have h := he (F.C j).coroot
    unfold w at h
    rw [(F.C i).adjoint_reflectionRepresentative,hg.2 j] at h
    by_cases hj : i = j
    · subst j
      rw [(F.C i).coroot_value,ite_eq_left (Finset.mem_insert_self _ _)] at h
      rw [ite_eq_right hi]
      simpa [two_smul] using h
    · simpa [F.root_coroot_eq_zero hj, Ne.symm hj] using h

/-- Conjugation on the compact Cartan by a single representative. -/
theorem reflection_conj (b : R.cartanCompactPart F.h) (i : Fin n) :
    (F.C i).reflectionRepresentative * ((b : R.zeroGroup) : G) * (F.C i).reflectionRepresentative⁻¹ =
      if (F.compactSigns b).toAdd i = 0 then ((b : R.zeroGroup) : G)
      else (F.C i).corootSign * ((b : R.zeroGroup) : G) := by
  let z := ((b : R.zeroGroup) : G)
  let w := (F.C i).reflectionRepresentative
  have he := R.exp_adjoint_eq z ((Real.pi / 2) • (F.C i).compactDirection)
  rw [map_smul,F.compactSigns_adjoint b i] at he
  by_cases hi : (F.compactSigns b).toAdd i = 0
  · rw [ite_eq_left hi] at he ⊢
    change w = z * w * z⁻¹ at he
    have hc : w * z = z * w := by simpa using congrArg (· * z) he
    change w * z * w⁻¹ = z
    rw [hc,mul_inv_cancel_right]
  · rw [ite_eq_right hi] at he ⊢
    rw [smul_neg,R.exp_neg] at he
    change w⁻¹ = z * w * z⁻¹ at he
    have hc : z * w⁻¹ = w * z := by
      simpa [mul_assoc] using congrArg (· * z) (congrArg Inv.inv he).symm
    change w * z * w⁻¹ = w ^ 2 * z
    rw [mul_assoc,hc,← mul_assoc,pow_two]

/-- Conjugation preserves the character on the compact Cartan wherever defined. -/
def PreservesCompactCharacter (χ : R.cartanCompactPart F.h →* ℂˣ) (g : G) : Prop :=
  ∀ b b' : R.cartanCompactPart F.h,
    g * ((b : R.zeroGroup) : G) * g⁻¹ = ((b' : R.zeroGroup) : G) → χ b' = χ b

variable {F} {I : Finset (Fin n)} {g : G} {χ : R.cartanCompactPart F.h →* ℂˣ}

theorem ActsByCorootReflections.conj_character (hg : F.ActsByCorootReflections I g)
    (hR : R.IsConnectedRealPoints) (hz : g ∈ R.zeroGroup)
    (ho : ∀ i ∈ I, χ (F.C i).cartanCorootSign = -1) (b : R.cartanCompactPart F.h) :
    ∃ b' : R.cartanCompactPart F.h,
      g * ((b : R.zeroGroup) : G) * g⁻¹ = ((b' : R.zeroGroup) : G) ∧
        χ b' = if reflectionForm I (F.compactSigns b).toAdd = 0 then χ b else -χ b := by
  induction I using Finset.induction_on generalizing g with
  | empty =>
    have h1 : F.ActsByCorootReflections ∅ 1 := by
      constructor <;> intros <;> simp
    have hm : (⟨g,hz⟩ : R.zeroGroup) ∈ R.cartanSubgroup F.h := by
      intro Y hY
      change R.adjoint g Y = Y
      simpa using hg.eq_on_cartan _ h1 ⟨Y,hY⟩
    have hc : g * ((b : R.zeroGroup) : G) = ((b : R.zeroGroup) : G) * g :=
      congrArg Subtype.val (R.commute_of_mem_cartanSubgroup hR F.hh.1 hm b.property.1).eq
    exact ⟨b,by rw [hc,mul_inv_cancel_right],by simp [reflectionForm]⟩
  | @insert i I hi ih =>
    let w := (F.C i).reflectionRepresentative
    let k := g * w⁻¹
    have hk : F.ActsByCorootReflections I k := hg.remove F hi
    have hkz : k ∈ R.zeroGroup := R.zeroGroup.mul_mem hz (R.zeroGroup.inv_mem
      (R.maximalCompact_le_zeroGroup (F.C i).reflectionRepresentative_mem_maximalCompact))
    obtain ⟨b',he,hχ⟩ := ih hk hkz (fun j hj => ho j (Finset.mem_insert_of_mem hj))
    have hgk : g = k * w := (inv_mul_cancel_right g w).symm
    have heq : g * ((b : R.zeroGroup) : G) * g⁻¹ =
        k * (w * ((b : R.zeroGroup) : G) * w⁻¹) * k⁻¹ := by
      rw [hgk,mul_inv_rev]; simp only [mul_assoc]
    rw [heq,F.reflection_conj]
    have hsum : reflectionForm (insert i I) (F.compactSigns b).toAdd =
        (F.compactSigns b).toAdd i + reflectionForm I (F.compactSigns b).toAdd :=
      Finset.sum_insert hi
    rw [hsum]
    by_cases hs : (F.compactSigns b).toAdd i = 0
    · rw [ite_eq_left hs,hs,zero_add]
      exact ⟨b',he,hχ⟩
    · rw [ite_eq_right hs]
      have hf := hk.2 i
      rw [ite_eq_right hi] at hf
      have hc := (F.C i).commute_corootSign_of_adjoint hf
      refine ⟨(F.C i).cartanCorootSign * b',?_,?_⟩
      · change _ = (F.C i).corootSign * ((b' : R.zeroGroup) : G)
        rw [← mul_assoc,hc.eq,mul_assoc,mul_assoc,← mul_assoc k,he]
      · rw [map_mul,ho i (Finset.mem_insert_self _ _),neg_one_mul,hχ]
        have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        have hi1 := (bit _).resolve_left hs
        rcases bit (reflectionForm I (F.compactSigns b).toAdd) with hj|hj <;>
          simp [hi1,hj,show (1 : ZMod 2) + 1 = 0 by decide]

theorem ActsByCorootReflections.preserves_iff (hg : F.ActsByCorootReflections I g)
    (hR : R.IsConnectedRealPoints) (hz : g ∈ R.zeroGroup)
    (ho : ∀ i ∈ I, χ (F.C i).cartanCorootSign = -1) :
    F.PreservesCompactCharacter χ g ↔ reflectionForm I ∈ F.signDual := by
  rw [F.mem_signDual_iff]
  constructor
  · intro hp b
    obtain ⟨b',he,hχ⟩ := hg.conj_character hR hz ho b
    by_contra h
    rw [ite_eq_right h,hp b b' he] at hχ
    have hn : (χ b : ℂ) = -(χ b : ℂ) := congrArg Units.val hχ
    exact (χ b).ne_zero (by linear_combination hn / 2)
  · intro hm b b' hb
    obtain ⟨c,he,hχ⟩ := hg.conj_character hR hz ho b
    have ec : b' = c := Subtype.ext (Subtype.ext (hb.symm.trans he))
    rw [ec,hχ,ite_eq_left (hm b)]

theorem ActsByCorootReflections.mem_parityDual (hg : F.ActsByCorootReflections I g)
    (hR : R.IsConnectedRealPoints) (hz : g ∈ R.zeroGroup)
    (ho : ∀ i ∈ I, χ (F.C i).cartanCorootSign = -1) (hp : F.PreservesCompactCharacter χ g)
    {ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup} (hv : ∀ i ∈ I, F.HasParityAt ρ i) :
    reflectionForm I ∈ F.parityDual ρ := by
  refine ⟨(hg.preserves_iff hR hz ho).mp hp, fun i hi => ?_⟩
  rw [reflectionForm_single,ite_eq_right (mt (hv i) hi)]

end RelativeCorootFamily
end Langlands.RealReductive.ParabolicPair
