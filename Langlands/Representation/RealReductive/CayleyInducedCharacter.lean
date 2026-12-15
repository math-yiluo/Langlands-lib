import Langlands.Representation.RealReductive.CayleyLeviClasses
import Langlands.Representation.RealReductive.CartanConjugationSections
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice
import Langlands.Representation.RealReductive.LeviWeylDiscriminant
import Langlands.Representation.RealReductive.ParabolicDiscriminant

/-! # Pointwise induction formula on a Cartan with compact inverse Cayley transform -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Langlands.LinearLieGroup
open scoped Langlands.RealReductive Classical

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair

variable (Q : ParabolicPair R)

/-- The normalized character on the norm-one Levi, evaluated on all of `M`. -/
def normalizedZeroLeviCharacter (Θδ : Q.zeroLevi.zeroGroup → ℂ) (m : Q.zeroLeviSubgroup) : ℂ :=
  (Real.sqrt |Q.zeroLevi.weylDiscriminant m| : ℂ) * Θδ (Q.zeroLeviZeroGroupEquiv.symm m)

theorem inducingCharacterTerm_eq_normalized (Θδ : Q.zeroLevi.zeroGroup → ℂ) (ν : Q.ComplexDual)
    (z : Q.leviSubgroup) : Q.inducingCharacterTerm Θδ ν z =
      Q.normalizedZeroLeviCharacter Θδ (Q.zeroLeviPart z) * Complex.exp (ν (Q.splitCoord z)) := by
  have hm : (⟨_, Q.mul_splitPartExp_inv_mem z⟩ : Q.zeroLeviSubgroup) ∈ Q.zeroLevi.zeroGroup := by rw [Q.zeroLevi_zeroGroup_eq_top]; trivial
  rw [inducingCharacterTerm, dite_eq_left hm, Q.leviGroup_weylDiscriminant]
  rfl

theorem inducingCharacterTerm_eq_normalized_of_mul (Θδ : Q.zeroLevi.zeroGroup → ℂ)
    (ν : Q.ComplexDual) (z : Q.leviSubgroup) (m : Q.zeroLeviSubgroup) (X : Q.splitPart)
    (he : (z : G) = (m : G) * (Q.splitPartExp X : G)) :
    Q.inducingCharacterTerm Θδ ν z = Q.normalizedZeroLeviCharacter Θδ m * Complex.exp (ν X) := by
  let m' : Q.leviSubgroup := ⟨m, Q.zeroLeviSubgroup_le_leviSubgroup m.property⟩
  have he' : z = m' * Q.splitPartExp X := Subtype.ext he
  have hm : (m' : G) ∈ Q.zeroLeviSubgroup := m.property
  have hm' : Q.zeroLeviPart (m' * Q.splitPartExp X) = m :=
    Subtype.ext (Q.zeroLeviPart_mul_splitPartExp_of_mem hm X)
  rw [Q.inducingCharacterTerm_eq_normalized, he', hm', Q.splitCoord_mul_splitPartExp hm]

set_option maxHeartbeats 1300000 in
theorem continuousOn_inducingCharacterTerm (hR : R.IsConnectedRealPoints)
    {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup} {ν : Q.ComplexDual}
    {μM : Measure Q.zeroLevi.zeroGroup} {χM : Q.zeroLevi.splitComponent →* ℂˣ}
    {Θδ : Q.zeroLevi.zeroGroup → ℂ} (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ) :
    ContinuousOn (Q.inducingCharacterTerm Θδ ν) {z : Q.leviSubgroup | R.IsRegular (z : G)} := by
  have hν : Continuous ν := (show Q.splitPart →ₗ[ℝ] ℂ from ν).continuous_of_finiteDimensional
  have hm := Q.zeroLeviZeroGroupEquiv.symm.continuous.comp Q.continuous_zeroLeviPart
  have hc := (Q.zeroLevi.continuous_weylDiscriminant.comp Q.continuous_zeroLeviPart).abs.sqrt
  simp only [show Q.inducingCharacterTerm Θδ ν = _ from funext (Q.inducingCharacterTerm_eq_normalized Θδ ν),
    normalizedZeroLeviCharacter]
  refine ContinuousOn.mul (ContinuousOn.mul (Complex.continuous_ofReal.comp hc).continuousOn
    (hδ.1.comp hm.continuousOn ?_)) (Complex.continuous_exp.comp
      (hν.comp Q.continuous_splitCoord)).continuousOn
  intro z hz
  change Q.zeroLevi.IsRegular (Q.zeroLeviPart z)
  rw [← Q.leviGroup_isRegular_iff]
  have hne : |R.weylDiscriminant (z : G)| ≠ 0 := abs_ne_zero.mpr hz
  rw [Q.abs_weylDiscriminant_levi hR z] at hne
  exact abs_ne_zero.mp (right_ne_zero_of_mul hne)

end ParabolicPair

namespace RealReductiveGroup.RealCartanRootTriple

variable
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "x" => splitLeviPoint Q hQ
local notation "y" => P.reflectedLeviPoint hh ht Q hQ

include ht hQ in
set_option maxHeartbeats 1600000 in
theorem inducedCartanCharacter_pair [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
    {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup} {ν : Q.ComplexDual}
    (hd : Q.IsBasicData δ ν) (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
    {χM : Q.zeroLevi.splitComponent →* ℂˣ} {Θδ : Q.zeroLevi.zeroGroup → ℂ}
    (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ)
    {χ : R.splitComponent →* ℂˣ}
    (hχ : ∀ (a : R.splitComponent) (v : (Q.normalizedInduction δ ν).Space),
      (Q.normalizedInduction δ ν).action (a : G) v = (↑((χ a)⁻¹) : ℂ) • v)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ ν) χ μ Θ)
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure]
    (b : R.cartanSubgroup h) (hb : R.IsRegular (b : G)) :
      (Real.sqrt |R.weylDiscriminant (b : G)| : ℂ) * Θ b =
        Q.inducingCharacterTerm Θδ ν (x b) + Q.inducingCharacterTerm Θδ ν (y b) := by
  let U := {a : R.cartanSubgroup h | R.IsRegular (a : G)}
  let F (a : R.cartanSubgroup h) := (Real.sqrt |R.weylDiscriminant (a : G)| : ℂ) * Θ a
  let J (a : R.cartanSubgroup h) :=
    Q.inducingCharacterTerm Θδ ν (x a) + Q.inducingCharacterTerm Θδ ν (y a)
  have hi : Continuous (fun a : R.cartanSubgroup h => (a : G)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ho : IsOpen U := R.isOpen_regularSet.preimage hi
  have hae : F =ᵐ[μH.restrict U] J := (ae_restrict_iff' ho.measurableSet).mpr
    (P.ae_inducedCartanCharacter_pair hh ht Q hQ hR hd μM hδ hχ μ hΘ μH)
  have hf : ContinuousOn F U :=
    (Complex.continuous_ofReal.comp (R.continuous_weylDiscriminant.comp hi).abs.sqrt).continuousOn.mul
      (hΘ.1.comp continuous_subtype_val.continuousOn fun _ ha => ha)
  have hc := Q.continuousOn_inducingCharacterTerm (ν := ν) hR hδ
  have hx : Continuous (x) := hi.subtype_mk _
  have hy : Continuous (y) := ((continuous_const.mul hi).mul continuous_const).subtype_mk _
  have hj : ContinuousOn J U := (hc.comp hx.continuousOn fun _ ha => ha).add
    (hc.comp hy.continuousOn fun a ha => (R.isRegular_conjugate_iff _ (a : G)).mpr ha)
  exact Measure.eqOn_open_of_ae_eq hae ho hf hj hb

include ht hQ in
set_option maxHeartbeats 1600000 in
theorem inducedCartanCharacter_coroot [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
    {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup} {ν : Q.ComplexDual}
    (hd : Q.IsBasicData δ ν) (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
    {χM : Q.zeroLevi.splitComponent →* ℂˣ} {Θδ : Q.zeroLevi.zeroGroup → ℂ}
    (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ)
    {χ : R.splitComponent →* ℂˣ}
    (hχ : ∀ (a : R.splitComponent) (v : (Q.normalizedInduction δ ν).Space),
      (Q.normalizedInduction δ ν).action (a : G) v = (↑((χ a)⁻¹) : ℂ) • v)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ ν) χ μ Θ)
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure]
    (b : R.cartanSubgroup h) (hb : R.IsRegular (b : G)) (m : Q.zeroLeviSubgroup) (t : ℝ)
    (hm : Commute P.reflectionRepresentative (m : G))
    (he : (b : G) = (m : G) * R.exp (t • (P.coroot : R.lieAlgebra))) :
    (Real.sqrt |R.weylDiscriminant (b : G)| : ℂ) * Θ b =
      Q.normalizedZeroLeviCharacter Θδ m *
        (Complex.exp (ν (t • P.corootInSplitPart Q hQ)) +
          Complex.exp (ν ((-t) • P.corootInSplitPart Q hQ))) := by
  have hw : R.adjoint P.reflectionRepresentative (P.coroot : R.lieAlgebra) =
      -(P.coroot : R.lieAlgebra) := by
    rw [P.adjoint_reflectionRepresentative, P.coroot_value]
    norm_num [two_smul]
  have he' : (y b : G) = (m : G) * (Q.splitPartExp ((-t) • P.corootInSplitPart Q hQ) : G) := by
    change P.reflectionRepresentative * (b : G) * P.reflectionRepresentative⁻¹ =
      (m : G) * R.exp ((-t) • (P.coroot : R.lieAlgebra))
    rw [he, ← mul_assoc, hm.eq, mul_assoc (m : G), mul_assoc (m : G), ← R.exp_adjoint_eq,
      map_smul, hw, smul_neg, neg_smul]
  rw [P.inducedCartanCharacter_pair hh ht Q hQ hR hd μM hδ hχ μ hΘ μH b hb,
    Q.inducingCharacterTerm_eq_normalized_of_mul Θδ ν (x b) m (t • P.corootInSplitPart Q hQ) he,
    Q.inducingCharacterTerm_eq_normalized_of_mul Θδ ν (y b) m _ he', mul_add]

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
