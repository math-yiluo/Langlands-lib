import Langlands.Representation.RealReductive.VoganCoefficientOperators
import Langlands.Representation.RealReductive.RealCartanRootReflection
import Langlands.Representation.RealReductive.RankOneParabolicCompact

/-! # Compact root generators and the normalizer of the split part -/

noncomputable section
namespace Langlands.RealReductive
open scoped Real
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- The Weyl normalizer regarded as a subgroup of the maximal compact. -/
def compactWeylNormalizer : Subgroup R.maximalCompact :=
  P.weylNormalizer.comap R.maximalCompact.subtype

theorem mem_compactWeylNormalizer_of_mapsTo (k : R.maximalCompact)
    (h : ∀ X ∈ P.splitLiePart, R.adjoint (k : G) X ∈ P.splitLiePart) :
    k ∈ P.compactWeylNormalizer := by
  let S := P.splitLiePart.toSubmodule
  have hin : S.map (R.adjoint (k : G)).toLinearMap ≤ S := by
    rintro _ ⟨X,hX,rfl⟩
    exact h X hX
  have he := Submodule.eq_of_le_of_finrank_eq hin (LinearEquiv.finrank_map_eq (R.adjoint (k : G)) S)
  refine P.mem_weylNormalizer.mpr ⟨k.property,fun H hH => ?_⟩
  let X : R.lieAlgebra := ⟨H,P.splitPart_le hH⟩
  have hx : X ∈ S := hH
  have hxi : R.adjoint (k : G)⁻¹ X ∈ S := by
    obtain ⟨Y,hY,hy⟩ := he.ge hx
    change R.adjoint (k : G) Y = X at hy
    rw [← hy,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]
    exact hY
  have hxf := P.mem_splitLiePart.mp (h X hx)
  have hxb := P.mem_splitLiePart.mp hxi
  rw [R.ad_apply,R.ad_apply]
  rw [R.coe_adjoint_apply] at hxf hxb
  exact ⟨hxf,hxb⟩

end ParabolicPair

namespace VoganRealRootTriple
variable {P : ParabolicPair R} {α : Module.Dual ℝ P.splitPart} (D : VoganRealRootTriple P α)

private def splitProjection (P : ParabolicPair R) : P.splitLiePart →ₗ[ℝ] P.splitPart where
  toFun X := ⟨X.val.val,X.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of the real-root triple formalism to the abelian split algebra. -/
def splitTriple : R.RealCartanRootTriple P.splitLiePart
    (Complex.ofRealCLM.toLinearMap.comp (α.comp (splitProjection P))) where
  positive := D.positive
  coroot := ⟨D.neutral,D.coroot.property⟩
  positive_bracket X := Subtype.ext ((P.mem_rootSpace.mp D.positive_mem).2 (splitProjection P X))
  negative_bracket X := by
    have hn : -R.lieCartan D.positive = R.daggerLie D.positive := neg_neg _
    rw [← hn]
    exact Subtype.ext ((P.mem_rootSpace.mp D.negative_mem).2 (splitProjection P X))
  coroot_value := D.coroot_value
  bracket := by
    have hn : -R.lieCartan D.positive = R.daggerLie D.positive := neg_neg _
    rw [← hn]
    exact Subtype.ext D.bracket

theorem quarter_mem : R.maximalCompactOneParameter D.compactGenerator.property (π / 2) ∈
    P.compactWeylNormalizer := by
  apply P.mem_compactWeylNormalizer_of_mapsTo
  intro Y hY
  have he : (D.compactGenerator : R.lieAlgebra) = D.splitTriple.compactDirection :=
    (sub_eq_add_neg _ _).symm
  change R.adjoint (R.exp ((π / 2) • (D.compactGenerator : R.lieAlgebra))) Y ∈ P.splitLiePart
  rw [he]
  let X : P.splitLiePart := ⟨Y,hY⟩
  change R.adjoint D.splitTriple.reflectionRepresentative (X : R.lieAlgebra) ∈ P.splitLiePart
  rw [D.splitTriple.adjoint_reflectionRepresentative X]
  exact P.splitLiePart.sub_mem hY (P.splitLiePart.smul_mem _ D.splitTriple.coroot.property)

theorem neg_quarter_mem : R.maximalCompactOneParameter D.compactGenerator.property (-π / 2) ∈
    P.compactWeylNormalizer := by
  have he : R.maximalCompactOneParameter D.compactGenerator.property (-π / 2) =
      (R.maximalCompactOneParameter D.compactGenerator.property (π / 2))⁻¹ := by
    apply Subtype.ext
    change R.exp ((-π / 2) • (D.compactGenerator : R.lieAlgebra)) =
      (R.exp ((π / 2) • (D.compactGenerator : R.lieAlgebra)))⁻¹
    rw [neg_div,neg_smul,R.exp_neg]
  rw [he]
  exact P.compactWeylNormalizer.inv_mem D.quarter_mem

end VoganRealRootTriple

namespace VoganCharacterData.IsFineCompactType
universe w
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group}
local notation "L" => Q.levi.group

/-- Normalizer stability of a subspace in a fine type already gives stability
under the entire compact Lie algebra of real directions. -/
theorem differential_mem (h : γ.IsFineCompactType Q P δ ν μ) (W : Submodule ℂ μ.module.Space)
    (hw : ∀ k ∈ P.compactWeylNormalizer, ∀ x ∈ W, μ.module.groupAction k x ∈ W)
    (X : (L).realKAlgebra) (x : μ.module.Space) (hx : x ∈ W) : μ.compactDifferential X x ∈ W := by
  have hr (Y : (L).realKAlgebra) (hy : Y ∈ P.reducedGenerators) (y : μ.module.Space) (hy' : y ∈ W) :
      μ.compactDifferential Y y ∈ W := by
    obtain ⟨α,ha,D,rfl⟩ := hy
    rw [h.generator_quarter_turn ha D,LinearMap.smul_apply,LinearMap.sub_apply]
    exact W.smul_mem _ (W.sub_mem (hw _ D.quarter_mem y hy') (hw _ D.neg_quarter_mem y hy'))
  have hs : X ∈ Submodule.span ℝ P.compactGenerators := by
    rw [P.span_compactGenerators h.1.isMinimal]; trivial
  change μ.differentialLinear X x ∈ W
  induction hs using Submodule.span_induction with
  | mem Y hY =>
    change μ.compactDifferential Y x ∈ W
    rcases hY with hz|hy|⟨U,hu,V,hv,rfl⟩
    · have hm (t : ℝ) : (L).maximalCompactOneParameter Y.property t ∈ P.compactWeylNormalizer := by
        have hk := (P.zeroWeightPath h.1.isMinimal Y hz t).property.1
        have hi := P.leviSubgroup.inv_mem hk
        refine P.mem_weylNormalizer.mpr ⟨((L).maximalCompactOneParameter Y.property t).property,
          fun H hH => ⟨?_,?_⟩⟩
        · exact (P.mem_leviSubgroup.mp hk H hH).symm ▸ hH
        · exact (P.mem_leviSubgroup.mp hi H hH).symm ▸ hH
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
      intro l hl
      have hd := μ.hasDerivAt_compactCoefficient Y x l 0
      have he (t : ℝ) := (W.mem_dualAnnihilator l).mp hl _ (hw _ (hm t) x hx)
      simp only [he,((L).isPairTangent_maximalCompactOneParameter Y.property).1,
        map_one,Module.End.one_apply] at hd
      exact hd.unique (hasDerivAt_const _ _)
    · exact hr Y hy x hx
    · rw [μ.differential_bracket,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply]
      exact W.sub_mem (hr U hu _ (hr V hv x hx)) (hr V hv _ (hr U hu x hx))
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,LinearMap.add_apply]; exact W.add_mem ha hb
  | smul c a _ ha => rw [map_smul,LinearMap.smul_apply,← Complex.coe_smul]; exact W.smul_mem _ ha

end VoganCharacterData.IsFineCompactType
end Langlands.RealReductive
