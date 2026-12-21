import Langlands.Endoscopy.GenericIntertwining.ArchimedeanModels
import Langlands.Representation.RealReductive.LanglandsClassification.CompactConjugateLanglandsData

/-! # Weyl lifts between smooth inductions from different Levi subgroups -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive
open private subgroupEquiv characterSquares_equiv continuousConjugation from
  Langlands.Representation.RealReductive.LanglandsClassification.CompactConjugateLanglandsData
open private ambientAdjoint map_rootSpace positiveRoots_conjugate_iff map_nilradical from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}

section Transport

variable (g : G) (h : P.splitPart.map (R.ad g) = Q.splitPart)

include h in
theorem conj_mem_levi_iff (x : G) : g * x * g⁻¹ ∈ Q.leviSubgroup ↔ x ∈ P.leviSubgroup := by
  have he (X : 𝔸) : R.ad (g * x * g⁻¹) (R.ad g X) = R.ad g (R.ad x X) := by
    simp only [← R.ad_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [Q.mem_leviSubgroup, P.mem_leviSubgroup, ← h]
  constructor
  · intro hx X hX
    exact (ambientAdjoint R g).injective ((he X).symm.trans (hx _ (Submodule.mem_map_of_mem hX)))
  · rintro hx _ ⟨X, hX, rfl⟩
    rw [he, hx X hX]

/-- Pullback from the target full Levi to the source full Levi. -/
def fullLevi : Q.leviSubgroup ≃ₜ* P.leviSubgroup :=
  (subgroupEquiv (continuousConjugation g) P.leviSubgroup Q.leviSubgroup
    (conj_mem_levi_iff g h)).symm

theorem coe_fullLevi (x : Q.leviSubgroup) : (fullLevi g h x : G) = g⁻¹ * (x : G) * g := rfl

theorem character_square (x : Q.leviSubgroup) :
    (∀ χ : P.leviSubgroup →* ℝˣ, Continuous χ → χ (fullLevi g h x) ^ 2 = 1) ↔
      ∀ χ : Q.leviSubgroup →* ℝˣ, Continuous χ → χ x ^ 2 = 1 :=
  characterSquares_equiv (fullLevi g h) x

include h in
theorem conj_mem_zeroLevi_iff (x : G) :
    g * x * g⁻¹ ∈ Q.zeroLeviSubgroup ↔ x ∈ P.zeroLeviSubgroup := by
  constructor
  · rintro ⟨hx, hc⟩
    let m : P.leviSubgroup := ⟨x, (conj_mem_levi_iff g h x).mp hx⟩
    exact ⟨m.property, (characterSquares_equiv (fullLevi g h).symm m).mp hc⟩
  · rintro ⟨hx, hc⟩
    let m : P.leviSubgroup := ⟨x, hx⟩
    exact ⟨((fullLevi g h).symm m).property,
      (characterSquares_equiv (fullLevi g h).symm m).mpr hc⟩

/-- A representative matching split components gives a lift even when it changes chambers. -/
def ofSplit : WeylLift P Q where
  rep := g
  levi := (subgroupEquiv (continuousConjugation g)
    P.zeroLeviSubgroup Q.zeroLeviSubgroup (conj_mem_zeroLevi_iff g h)).symm
  split := (ParabolicPair.conjugateSplitEquiv P h).symm
  conjM _ := rfl
  conjA X := by
    rw [P.coverA_id, Q.coverA_id]
    conv_rhs => arg 2; rw [← inv_inv g]
    rw [← R.exp_adjoint_apply]
    congr 1
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← R.ad_apply]
    rfl

@[simp] theorem ofSplit_rep : (ofSplit g h).rep = g := rfl

theorem coe_ofSplit_split (X : Q.splitPart) : ((ofSplit g h).split X : 𝔸) = R.ad g⁻¹ X := rfl

theorem fullLevi_splitPartExp (X : Q.splitPart) :
    fullLevi g h (Q.splitPartExp X) = P.splitPartExp ((ofSplit g h).split X) := by
  apply Subtype.ext
  rw [coe_fullLevi, Q.coe_splitPartExp, P.coe_splitPartExp, ← Q.coverA_id, ← P.coverA_id,
    (ofSplit g h).conjA, ofSplit_rep]

theorem splitCoord_fullLevi (x : Q.leviSubgroup) :
    P.splitCoord (fullLevi g h x) = (ofSplit g h).split (Q.splitCoord x) := by
  let m := x * (Q.splitPartExp (Q.splitCoord x))⁻¹
  have hm : (fullLevi g h m : G) ∈ P.zeroLeviSubgroup :=
    ⟨(fullLevi g h m).property, (character_square g h m).mpr (Q.mul_splitPartExp_inv_mem x).choose_spec⟩
  have e : fullLevi g h m * P.splitPartExp ((ofSplit g h).split (Q.splitCoord x)) =
      fullLevi g h x := by
    rw [← fullLevi_splitPartExp, ← map_mul, show m * _ = x from inv_mul_cancel_right _ _]
  exact e ▸ P.splitCoord_mul_splitPartExp hm _

theorem rootSpace_map (α : Module.Dual ℝ P.splitPart) :
    (P.rootSpace α).map (R.ad g) = Q.rootSpace ((ofSplit g h).split.dualMap α) :=
  map_rootSpace h α

variable (hp : Q.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom)

include hp in
theorem positive_iff (α : Module.Dual ℝ P.splitPart) :
    (ofSplit g h).split.dualMap α ∈ Q.positiveRoots ↔ α ∈ P.positiveRoots :=
  positiveRoots_conjugate_iff hp h α

include hp h in
theorem nilradical_map : P.nilradical.map (R.ad g) = Q.nilradical :=
  map_nilradical hp h

include hp h in
theorem inductionSubgroup_map : P.inductionSubgroup.map (MulAut.conj g).toMonoidHom =
    Q.inductionSubgroup := by
  have hl : P.leviSubgroup.map (MulAut.conj g).toMonoidHom = Q.leviSubgroup := by
    ext y
    obtain ⟨x, rfl⟩ := (MulAut.conj g).surjective y
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    exact (conj_mem_levi_iff g h x).symm
  rw [ParabolicPair.inductionSubgroup, Subgroup.map_sup, hl, (parabolicConjugation P Q g hp h).1]
  rfl

include hp in
theorem carries_ofSplit : (ofSplit g h).Carries := by
  obtain ⟨hn, hr⟩ := parabolicConjugation P Q g hp h
  constructor
  · intro n
    have ht : (n : G) ∈ Q.nilradicalSubgroup := Q.coverN_id.le n.2
    rw [← hn, Subgroup.mem_map_equiv] at ht
    exact P.coverN_id.ge ht
  · intro X
    have he := hr ((ParabolicPair.conjugateSplitEquiv P h).symm X)
    rw [LinearEquiv.apply_symm_apply] at he
    exact he.symm

end Transport

/-- The transported pair, with the transported chamber. -/
def compact (P : ParabolicPair R) (k : R.maximalCompact) : WeylLift P (P.compactConjugate k) :=
  ofSplit (k : G) rfl

theorem carries_compact (P : ParabolicPair R) (k : R.maximalCompact) : (compact P k).Carries :=
  carries_ofSplit (k : G) rfl (P.parabolicSubgroup_compactConjugate k)

/-- A normalizer element acting with the original parabolic as target. -/
def normalizer (P : ParabolicPair R) (w : P.weylNormalizer) : WeylLift P P :=
  ofSplit (w : G) (by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact ((P.mem_weylNormalizer.mp w.2).2 Y hY).1
    · intro hX
      exact ⟨_, ((P.mem_weylNormalizer.mp w.2).2 X hX).2, (ambientAdjoint R (w : G)).right_inv X⟩)

theorem parameter_normalizer (P : ParabolicPair R) (w : P.weylNormalizer) (ν : P.ComplexDual) :
    (normalizer P w).parameter ν = P.weylParam w ν := rfl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
