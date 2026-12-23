import Langlands.Endoscopy.Weighted.AdjointExpansionReduction
import Langlands.Endoscopy.Weighted.FixedAssociatedConjugate
import Langlands.Endoscopy.Weighted.ParabolicConjugateDescent
import Langlands.Endoscopy.Weighted.GradeWeightCompatibility
import Langlands.Endoscopy.Weighted.WeightTwoDescent
import Langlands.Endoscopy.Weighted.AdjointSuccessiveApproximation
import Langlands.Endoscopy.Weighted.GradeBracketLift
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.SplitRankTransport

/-!
# Proof of the descent of associated cocharacters, given the adjoint expansion

This file proves `AdjointExpansionReductionStatement`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

set_option backward.isDefEq.respectTransparency false

attribute [local instance] baseChange_isAffineHom

section Instances

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {G : GroupScheme (Spec (CommRingCat.of k))}

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangedLocallyOfFiniteType' [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := by
  change LocallyOfFiniteType
    (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k L))
  infer_instance

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangedSmooth [Smooth G.X.hom] :
    Smooth ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := by
  change Smooth (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k L))
  infer_instance

end Instances

/-- The adjoint action of a rational point fixed by an action preserves its weight spaces. -/
theorem smul_mem_lieWeightSpace_of_isFixed {k : Type u} [Field k]
    {H G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (a : AutomorphicAction H G) {x : GroupScheme.rationalPoints G} (hx : a.IsFixed x)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ H) (α : characterLattice T)
    {v : Additive (lieKernel G k)} (hv : v ∈ a.lieWeightSpace j α) :
    x • v ∈ a.lieWeightSpace j α := by
  change adjoint G k (AffineWeil.sectionsCoeffEquiv k G x) v ∈ _
  rw [← Geometry.Building.constantPoint_eq_sectionsCoeffEquiv]
  refine adjoint_mem_lieWeightSpace a _ ?_ j α hv
  intro B _ _ h
  simp only [Lie.affineMap_apply, GroupScheme.constantPoint, ← Category.assoc]
  exact hx _ _ h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- **Descent of associated cocharacters, given the adjoint expansion.** -/
theorem adjointExpansionReduction : AdjointExpansionReductionStatement.{u} := by
  intro hA hP hS k _ _ G _ hG N hN hrank m _ hm a C _ _ j hj hjc r X hX hnil
  classical
  let L := AlgebraicClosure k
  have : IsGalois k L := {}
  have : Smooth G.X.hom := hG.smooth
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : CharP L (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k L).injective (ringChar k)
  -- Associated cocharacter data over `L`, and step (i): a conjugate fixed by `μ_m`.
  obtain ⟨φ, hφ⟩ := hP k G hG N hN hrank L X hnil
  obtain ⟨w, hw, ψ, hψ⟩ := exists_identityComponent_comp_eq_innerIso (ringChar k) hm a hj hX φ hφ
  -- Step (ii): descent to `k` through the connected fixed group.
  have hH : IsConnectedReductive (identityComponent C) :=
    FiniteOrderFixed.isConnectedReductive_of_diagonalizableAction hG a j hj hjc
  have hιc : IsClosedSubgroup (identityComponentι C ≫ j) :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hjc
  have hmono : Mono ((GroupScheme.baseChange (algebraBaseMap k L)).map
      (identityComponentι C ≫ j)).hom.hom.left :=
    IsClosedSubgroup.mono (hιc.baseChange _)
  obtain ⟨χ₁, g, hg, hχ₁⟩ := exists_cocharacter_baseChange_mem_parabolicConjugateFamily hH
    (identityComponentι C ≫ j) hmono φ hφ.2.2.2
    ⟨ψ, w, Dynamic.unipotent_le_parabolic φ _ hw, hψ⟩
  obtain ⟨u, hu, hgu⟩ := Dynamic.exists_mem_unipotent_comp_innerIso_hom_eq φ hg
  let φ₁ := χ₁ ≫ identityComponentι C ≫ j
  have hφ₁L : Dynamic.baseChangeCocharacter (algebraBaseMap k L) φ₁ =
      φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso u).hom := by
    rw [Dynamic.baseChangeCocharacter_comp, hχ₁, hgu]
  -- Step (iii a): the weight-two part over `L` and its descent to `k`.
  have hY := smul_mem_weightSpace_innerIso φ u hφ.1
  have hXY := sub_smul_mem_weightAtLeast_of_mem_unipotent hA φ hu hφ.1
  have hC := noNegativeCentralizer_innerIso φ u hφ.2.1
  rw [show (2 : ℤ) + 1 = 3 by norm_num] at hXY
  rw [← hφ₁L] at hY hXY hC
  obtain ⟨hX2, hdesc⟩ := weightTwo_descent (L := L) φ₁ hY hXY hC
  -- Step (iii b): grade compatibility and successive approximation.
  have hfixν : ∀ (B : Type u) [CommRing B] [Algebra k B]
      (h : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
      (t : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp B),
        a.act h (t ≫ φ₁.hom.hom) = t ≫ φ₁.hom.hom := by
    intro B _ _ h t
    have e : t ≫ φ₁.hom.hom = (t ≫ (χ₁ ≫ identityComponentι C).hom.hom) ≫ j.hom.hom := by
      simp only [φ₁, Grp.comp_hom_hom, Category.assoc]
    rw [e]
    exact act_comp_eq_of_isRepresentedBy a hj h _
  have hVgr : ∀ n : ℤ, ∀ v ∈ grade a r ⊓ weightAtLeast φ₁ n,
      ∃ r' ∈ grade a r ⊓ weightSpace φ₁ (Gm.powerHom (Spec (CommRingCat.of k)) n),
        v - r' ∈ weightAtLeast φ₁ (n + 1) :=
    fun n v hv => exists_leading_mem_lieWeightSpace a φ₁ hfixν _ _ n hv
  obtain ⟨X₂, ⟨hX₂g, hX₂w⟩, hXX₂⟩ := hVgr 2 X ⟨hX, hX2⟩
  rw [show (2 : ℤ) + 1 = 3 by norm_num] at hXX₂
  have hC₂ := hdesc X₂ hX₂w hXX₂
  have hVad : ∀ v ∈ (Dynamic.unipotent χ₁).rationalPoints, ∀ y ∈ grade a r,
      rationalPoints.map (identityComponentι C ≫ j) v • y ∈ grade a r := by
    intro v _ y hy
    have hx : a.IsFixed (rationalPoints.map (identityComponentι C ≫ j) v) := by
      have hm' : (v ≫ (identityComponentι C).hom.hom) ≫ j.hom.hom ∈ a.fixedSubgroup.carrier _ := by
        rw [← hj.2]
        exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
      rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
      exact hm'
    exact smul_mem_lieWeightSpace_of_isFixed a hx _ _ hy
  have hsurj : ∀ i : ℤ, 1 ≤ i →
      ∀ y ∈ grade a r ⊓ weightSpace φ₁ (Gm.powerHom (Spec (CommRingCat.of k)) (i + 2)),
        ∃ z ∈ weightSpace χ₁ (Gm.powerHom (Spec (CommRingCat.of k)) i),
          ⁅Lie.targetMapLinear (identityComponentι C ≫ j) k z, X₂⁆ = y := by
    intro i hi y hy
    exact grade_bracket_lift a j hj r χ₁ i hX₂g hX₂w hy (hS k G hG N hN hrank φ₁ X₂ hX₂w hC₂ i hi y hy.2)
  have hA' := hA k (identityComponent C) G (identityComponentι C ≫ j) χ₁
  obtain ⟨v, -, hvX⟩ := exists_unipotent_smul_eq_of_bracket_surjective
    (identityComponentι C ≫ j) χ₁ hA'.1 hA'.2 (grade a r) hVad hVgr hX₂w hX₂g hsurj hX hXX₂
  -- The cocharacter `Int(v) ∘ χ₁`.
  refine ⟨χ₁ ≫ ((identityComponent C).innerIso v).hom, ?_, ?_⟩
  · have heq : (χ₁ ≫ ((identityComponent C).innerIso v).hom) ≫ identityComponentι C ≫ j =
        φ₁ ≫ (G.innerIso (rationalPoints.map (identityComponentι C ≫ j) v)).hom := by
      rw [Category.assoc, ← comp_innerIso_hom_comp, ← Category.assoc, rationalPoints.map_apply]
    rw [heq, ← hvX]
    exact smul_mem_weightSpace_innerIso φ₁ _ hX₂w
  · have heq : (χ₁ ≫ ((identityComponent C).innerIso v).hom) ≫ identityComponentι C ≫ j =
        φ₁ ≫ (G.innerIso (rationalPoints.map (identityComponentι C ≫ j) v)).hom := by
      rw [Category.assoc, ← comp_innerIso_hom_comp, ← Category.assoc, rationalPoints.map_apply]
    rw [heq, ← hvX]
    exact noNegativeCentralizer_innerIso φ₁ _ hC₂

end Langlands.Endoscopy.Weighted.GradedNilpotent
