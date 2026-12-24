import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Torus.CentralWeightStability

/-! # Weight decompositions of grades for the fixed group -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {H : GroupScheme (Spec (CommRingCat.of k))}
    {A : Type u} [CommRing A] [Algebra k A]

namespace FixedAction

variable (a : AutomorphicAction H G)

/-- A fixed group element acts on the Lie algebra by an operator commuting
with every differential of the given action. -/
theorem commute (s : Lie.AffinePoints H A) (g : Lie.AffinePoints G A)
    (hg : g ∈ a.fixedSubgroup.carrier _) (x : Additive (lieKernel G A)) :
    a.differential s (adjoint G A g x) = adjoint G A g (a.differential s x) := by
  have he : a.act (Lie.constant H s) (Lie.constant G g) = Lie.constant G g :=
    (a.mem_fixedSubgroup.mp hg) _
      ((algSpec _).map (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom (CommRingCat.of k) A A)).op) _
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [AutomorphicAction.differential_val, adjoint_val, adjoint_val,
    AutomorphicAction.differential_val, a.act_mul_right, a.act_mul_right, a.act_inv, he]

theorem stable {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (τ : T.toGrp ⟶ H) (α : characterLattice T)
    (g : Lie.AffinePoints G k) (hg : g ∈ a.fixedSubgroup.carrier _)
    (x : Additive (lieKernel G k)) (hx : x ∈ a.lieWeightSpace τ α) :
    adjoint G k g x ∈ a.lieWeightSpace τ α := by
  intro A _ _ t
  rw [adjoint_naturality, Lie.affineMap_apply, commute a _ _ (a.fixedSubgroup.comp_mem _ hg),
    hx A t, map_smul]

open splitTorus

variable {I : Type u} [Fintype I] [DecidableEq I]
    (i : splitTorus (Spec (CommRingCat.of k)) I ⟶ G)
    (hi : i.hom.hom ∈ a.fixedSubgroup.carrier _)

include hi in
theorem preserve (s : Lie.AffinePoints H A) (n : I → ℤ) (y : Additive (lieKernel G A))
    (hy : HasUniversalWeight G I i A n y) :
    HasUniversalWeight G I i A n (a.differential s y) := by
  unfold HasUniversalWeight extendedUniversalAdjoint at *
  rw [a.differential_naturality, ← commute a _ _ (a.fixedSubgroup.comp_mem _ hi), hy, map_smul]

variable [LocallyOfFiniteType G.X.hom]

/-- An additive map preserving universal weights commutes with coefficient extraction
on vectors extended from the ground field. -/
theorem project (f : Additive (lieKernel G A) → Additive (lieKernel G A))
    (hzero : f 0 = 0) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hf : ∀ n y, HasUniversalWeight G I i A n y → HasUniversalWeight G I i A n (f y))
    (m : I → ℤ) (x : Additive (lieKernel G k)) :
    universalWeightProjection (i := i) m (f (lieKernelMapLinear G (Algebra.ofId k A) x)) =
      f (lieKernelMapLinear G (Algebra.ofId k A) (universalAdjointCoefficients I G i x m)) := by
  classical
  have hx : x ∈ ⨆ ψ : characterLattice (commGroupScheme (Spec (CommRingCat.of k)) I),
      weightSpace i ψ := by
    rw [(isInternal_weightSpace k I G i).submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction (weightSpace (T := commGroupScheme (Spec (CommRingCat.of k)) I) i)
    (motive := fun x => universalWeightProjection (i := i) m
      (f (lieKernelMapLinear G (Algebra.ofId k A) x)) =
      f (lieKernelMapLinear G (Algebra.ofId k A) (universalAdjointCoefficients I G i x m)))
    hx ?_ ?_ ?_
  · intro ψ w hw
    obtain ⟨n, rfl⟩ := (characterLatticeEquiv k I).symm.surjective ψ
    have h := hf n _ (hasUniversalWeight_of_mem_weightSpace A n hw)
    rw [universalWeightProjection, kernelCoefficient_of_hasUniversalWeight h,
      universalAdjointCoefficients_of_mem_weightSpace k I G i n w hw, Finsupp.single_apply]
    split_ifs <;> simp only [map_zero, hzero]
  · rw [map_zero, hzero, map_zero, Finsupp.zero_apply, map_zero, hzero,
      universalWeightProjection, kernelCoefficient_of_hasUniversalWeight
        (HasUniversalWeight.zero (G := G) (i := i) (A := A) m), ite_eq_left rfl]
  · intro x y hx hy
    rw [map_add, hadd, universalWeightProjection_add, hx, hy, map_add,
      Finsupp.add_apply, map_add, hadd]

variable {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (τ : T.toGrp ⟶ H) (α : characterLattice T)

include hi in
/-- Each coefficient of the split torus action belongs to the same grade as the input. -/
theorem coefficient_mem (x : Additive (lieKernel G k)) (hx : x ∈ a.lieWeightSpace τ α)
    (m : I → ℤ) : universalAdjointCoefficients I G i x m ∈ a.lieWeightSpace τ α := by
  intro A _ _ t
  let d := a.differential (t ≫ τ.hom.hom)
  let c : A := Lie.characterValue α t
  have h₁ := project i d (map_zero d) (map_add d) (preserve a i hi (t ≫ τ.hom.hom)) m x
  have h₂ := project i (fun y : Additive (lieKernel G A) => c • y) (smul_zero _) (smul_add c)
    (fun _ _ h => h.smul c) m x
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  exact congrArg (universalWeightProjection (i := i) m) (hx A t)

include hi in
theorem graded_split : a.lieWeightSpace τ α ≤
    ⨆ ψ : characterLattice (commGroupScheme (Spec (CommRingCat.of k)) I),
      a.lieWeightSpace τ α ⊓ weightSpace i ψ := by
  intro x hx
  rw [← characterAdjointCoefficients_sum k I G i x]
  apply Submodule.sum_mem
  intro ψ _
  refine Submodule.mem_iSup_of_mem ψ ⟨?_, characterAdjointCoefficients_mem k I G i x ψ⟩
  rw [characterAdjointCoefficients_apply]
  exact coefficient_mem a i hi τ α x hx _

/-- Specialization to the integer weights of a cocharacter with fixed image. -/
theorem graded (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (hν : ν.hom.hom ∈ a.fixedSubgroup.carrier _) :
    a.lieWeightSpace τ α ≤ ⨆ n : ℤ, a.lieWeightSpace τ α ⊓ weightSpace ν (Gm.powerHom _ n) := by
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  have h := graded_split a (e.inv ≫ ν) (a.fixedSubgroup.comp_mem e.inv.hom.hom hν) τ α
  refine h.trans (iSup_le fun ψ => ?_)
  obtain ⟨n, hn⟩ := Gm.powerHom_surjective k (characterLattice.comapIso e ψ)
  rw [← weightSpace_comapIso e ν ψ, ← hn]
  exact le_iSup_of_le n le_rfl

end FixedAction

variable {m : ℕ} [NeZero m] (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    {C : GroupScheme (Spec (CommRingCat.of k))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (j : C ⟶ G) (hj : a.fixedSubgroup.IsRepresentedBy j) (r : ZMod m)

include hj in
omit [IsAffineHom G.X.hom] [NeZero m] in
private theorem inclusion_fixed :
    (identityComponentι C ≫ j).hom.hom ∈ a.fixedSubgroup.carrier _ := by
  rw [← hj.2]
  exact SubgroupFunctor.mem_range.mpr ⟨(identityComponentι C).hom.hom, rfl⟩

include hj in
/-- Rational conjugation through the identity component of the fixed group preserves each grade. -/
theorem grade_stable : ∀ u : rationalPoints (identityComponent C), ∀ x ∈ grade a r,
    rationalPoints.map (identityComponentι C ≫ j) u • x ∈ grade a r := by
  intro u x hx
  change adjoint G k (AffineWeil.sectionsCoeffEquiv k G
    (rationalPoints.map (identityComponentι C ≫ j) u)) x ∈ grade a r
  rw [AffineWeil.sectionsCoeffEquiv_target]
  unfold grade at *
  exact FixedAction.stable a _ _ _ (a.fixedSubgroup.comp_mem _ (inclusion_fixed a j hj)) x hx

variable [LocallyOfFiniteType G.X.hom]

include hj in
/-- Each grade is spanned by its intersections with the weight spaces of any cocharacter
of the connected fixed group. -/
theorem grade_graded (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ identityComponent C) :
    grade a r ≤ ⨆ n : ℤ,
      grade a r ⊓ weightSpace (χ ≫ identityComponentι C ≫ j) (Gm.powerHom _ n) := by
  unfold grade
  exact FixedAction.graded a _ _ _ (a.fixedSubgroup.comp_mem χ.hom.hom (inclusion_fixed a j hj))

end Langlands.Endoscopy.Weighted.GradedNilpotent
