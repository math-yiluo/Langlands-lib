import Langlands.Endoscopy.Weighted.FacetJumpWall
import Langlands.GroupScheme.Rational.RootSystemFromFactorPairs
import Langlands.GroupScheme.Rational.KernelCentralizerRelativeReflection
import Langlands.GroupScheme.Rational.RelativeReflectionProperties
import Langlands.GroupScheme.Rational.RootGeneratedWeylRepresentatives
import Mathlib.Algebra.Module.Rat

/-! # Normalizer representatives of Lie jumps in the sharp fixer -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LinearAlgebra.RationalSpan

namespace Langlands.Geometry.Building.ParahoricBuildingData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 140000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G}

open RelativeRoot

/-- A representative that reverses a double root and centralizes its kernel
has the corresponding properties for the short root. -/
private theorem descend_double {a : characterLattice P.S} {n : normalizerPoints P.i}
    (hflip : weylAction P.i n (2 • a) = -(2 • a))
    (hc : n.val ∈ (kernelCentralizer P.i (2 • a)).carrier (Over.mk (𝟙 _))) :
    weylAction P.i n a = -a ∧ n.val ∈ (kernelCentralizer P.i a).carrier (Over.mk (𝟙 _)) := by
  constructor
  · have hS : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
    let := HasUniqueDiv.of_module_rat (ℚ ⊗[ℤ] characterLattice P.S)
    apply hS.character_toRat_injective
    apply nsmul_right_injective (n := 2) (by decide)
    have h : 2 • weylAction P.i n a = 2 • (-a) := by
      rw [← map_nsmul, hflip, smul_neg]
    simpa only [map_nsmul] using congrArg toRat h
  · rw [mem_kernelCentralizer] at hc ⊢
    intro V b c
    let s := c ≫ (characterKernelι a).hom.hom
    have hs : s ≫ (CommGroupScheme.groupHom a).hom.hom = 1 :=
      (kernelPointsEquiv (CommGroupScheme.groupHom a) V c).property
    have hs2 : s ≫ (CommGroupScheme.groupHom (2 • a)).hom.hom = 1 := by
      rw [two_smul, comp_groupHom_add, hs, one_mul]
    let c' := (kernelPointsEquiv (CommGroupScheme.groupHom (2 • a)) V).symm ⟨s, hs2⟩
    have hc' : c' ≫ (characterKernelι (2 • a)).hom.hom = s :=
      congrArg Subtype.val ((kernelPointsEquiv (CommGroupScheme.groupHom (2 • a)) V).apply_symm_apply
        ⟨s, hs2⟩)
    rw [Grp.comp_hom_hom, ← Category.assoc]
    change Commute (b ≫ n.val) (s ≫ P.i.hom.hom)
    simpa only [Grp.comp_hom_hom, ← Category.assoc, hc'] using hc V b c'

/-- The converse for a multipliable root uses uniqueness of the reflection
in the relative Weyl group. Two lifts differ by a point centralizing the
entire torus, hence also the full scheme-theoretic kernel of the double. -/
private theorem ascend_double {a : characterLattice P.S} (ha : a ∈ relativeRoots P.i)
    (h2a : 2 • a ∈ relativeRoots P.i) {n : normalizerPoints P.i}
    (hflip : weylAction P.i n a = -a)
    (hc : n.val ∈ (kernelCentralizer P.i a).carrier (Over.mk (𝟙 _))) :
    weylAction P.i n (2 • a) = -(2 • a) ∧
    n.val ∈ (kernelCentralizer P.i (2 • a)).carrier (Over.mk (𝟙 _)) := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hS : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨m, -, hm, hmc⟩ := exists_rootGeneratedRepresentative P.i hS P.hasOppositeFactorPairs
    ⟨2 • a, h2a⟩
  obtain ⟨hm', hmc'⟩ := descend_double (P := P) (a := a) (n := m) hm hmc
  have hsys := hasRelativeRootSystem_of_hasOppositeFactorPairs P.i P.isConnectedReductive
    P.isMaximalSplitTorus P.hasOppositeFactorPairs
  have heq := hsys.eq_of_isRelativeReflection
    (hS.isRelativeReflection_of_mem_kernelCentralizer P.i a ha m hm' hmc')
    (hS.isRelativeReflection_of_mem_kernelCentralizer P.i a ha n hflip hc)
  have hz : m.val⁻¹ * n.val ∈ centralizerPoints P.i :=
    (QuotientGroup.eq.mp heq : m⁻¹ * n ∈
      (centralizerPoints P.i).subgroupOf (normalizerPoints P.i))
  have hz' : m.val⁻¹ * n.val ∈ (kernelCentralizer P.i (2 • a)).carrier (Over.mk (𝟙 _)) := by
    rw [mem_kernelCentralizer]
    intro V b c
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact centralizerPoints_le_torusCentralizer P.i hz V b _
  refine ⟨by rw [map_nsmul, hflip, smul_neg], ?_⟩
  simpa only [mul_inv_cancel_left] using
    ((kernelCentralizer P.i (2 • a)).carrier (Over.mk (𝟙 _))).mul_mem hmc hz'

/-- The valuation axiom for opposite pairs puts all three factors of the
normalizing element in root fixers when the initial value is zero. -/
theorem exists_sharp_reflection_of_zero {x : P.Apartment} {a : characterLattice P.S}
    (h : P.apartment.HasZeroRootValue x a) :
    ∃ n : normalizerPoints P.i, weylAction P.i n a = -a ∧
      n.val ∈ (kernelCentralizer P.i a).carrier (Over.mk (𝟙 _)) ∧ n.val ∈ P.sharpFixer {x} := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have ha := h.mem_relativeRoots
  obtain ⟨u, hu, hu1, h0⟩ := h.exists_ne_one
  obtain ⟨p, hp⟩ := P.hasOppositeFactorPairs a ha u hu hu1
  let n : normalizerPoints P.i := ⟨p.1 * u * p.2, hp.2.2⟩
  have hflip : weylAction P.i n a = -a :=
    hp.weylAction_eq_neg P.i P.isMaximalSplitTorus.isSplitSubtorus.1 ha.1 hu hu1
  have hneg : -a ∈ relativeRoots P.i := hflip ▸ weylAction_mapsTo_relativeRoots P.i n ha
  have hval {b : characterLattice P.S} (hb : b ∈ relativeRoots P.i) {v : rationalPoints G}
      (hv : v ∈ rootGroupPoints P.i b) (hzero : x.val b v = 0) : v ∈ P.sharpFixer {x} := by
    apply P.apartment.rootFixer_le_sharpFixer ⟨b, hb⟩ {x}
    refine P.apartment.mem_rootFixer.2 ⟨hv, fun y hy => ⟨hv, ?_⟩⟩
    rw [Set.mem_singleton_iff.mp hy]
    simp only [WithTop.coe_zero, hzero, le_refl]
  have h₁ := x.isValuation.opposite a ha u hu hu1 p.1 hp.1 p.2 hp.2.1 hp.2.2
  have h₂ := x.isValuation.opposite_snd ha hu hu1 hp.1 hp.2.1 hp.2.2
  rw [h0, add_zero] at h₁ h₂
  exact ⟨n, hflip, hp.mem_kernelCentralizer P.i hu, (P.sharpFixer {x}).mul_mem
    ((P.sharpFixer {x}).mul_mem (hval hneg hp.1 h₁) (hval ha hu h0)) (hval hneg hp.2.1 h₂)⟩

/-- A depth-zero jump gives a sharp-fixer representative centralizing the
kernel of the specified weight, even on a nonreduced ray. -/
theorem LieFiltrationData.exists_sharp_reflection_of_jump (L : P.LieFiltrationData)
    (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment)
    {α : characterLattice P.S} (hα : α ∈ relativeRoots P.i) {X : GenericLie 𝒪[F] G}
    (hw : GenericLie.equiv 𝒪[F] G X ∈ weightSpace P.i α)
    (hX : X ∈ L.lieFiltrationReal x 0)
    (hpos : ∀ d : ℚ, 0 < d → X ∉ L.lieFiltrationReal x (d : ℝ)) :
    ∃ n : normalizerPoints P.i, weylAction P.i n α = -α ∧
      n.val ∈ (kernelCentralizer P.i α).carrier (Over.mk (𝟙 _)) ∧ n.val ∈ P.sharpFixer {x} := by
  obtain ⟨a, ha, hαa, h⟩ := L.exists_zero_root_of_jump hP x hα hw hX hpos
  obtain ⟨n, hn, hc, hf⟩ : ∃ n : normalizerPoints P.i, weylAction P.i n a = -a ∧
      n.val ∈ (kernelCentralizer P.i a).carrier (Over.mk (𝟙 _)) ∧ n.val ∈ P.sharpFixer {x} := by
    rcases h with h | h
    · exact exists_sharp_reflection_of_zero (P := P) h
    · obtain ⟨n, hn, hc, hf⟩ := exists_sharp_reflection_of_zero (P := P) h
      obtain ⟨hn', hc'⟩ := descend_double (P := P) (n := n) (a := a) hn hc
      exact ⟨n, hn', hc', hf⟩
  rcases hαa with rfl | rfl
  · exact ⟨n, hn, hc, hf⟩
  · obtain ⟨hn', hc'⟩ := ascend_double (P := P) (n := n) ha.1 hα hn hc
    exact ⟨n, hn', hc', hf⟩

end Langlands.Geometry.Building.ParahoricBuildingData
