import Langlands.Endoscopy.Weighted.CentralizerCover
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.LinearAlgebra.GMFamiliesRoots
import Langlands.GroupScheme.SimplyConnected.CoverDynamicLift
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Dynamic.CommutingRefinements
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.SubgroupFunctor.CentralizerBaseChange

/-! # Cocharacters of `R_sc` adapted to a chamber of a face Levi subgroup

For a face `Q` of the chambers of the roots `R` in `𝔞_R`, with Levi subgroup `L_Q` of `D`, and a
cocharacter `ν'` of `A_R` regular for the roots of `L_Q`, the theorem
`FaceCover.exists_cocharacter` gives a cocharacter `νs` of the preimage `R_sc` of `R` in the
simply connected cover, whose centralizer in the preimage `L_sc` of `L_Q` is `R_sc` and whose
dynamic unipotent subgroup in `L_sc` maps into the unipotent radical of the parabolic subgroup
of `L_Q` defined by `ν'`. The genericity of the cocharacter `n • ν + ν'` of `A_R` (for the
cocharacter `ν` of the face and `n` large) is
`RootRealization.exists_isGenericCocharacter_combination`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

namespace RootRealization

variable {F : Type u} [Field F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}

/-- The pairing with a character `α` of `A₀`, extended to a real linear form on
`ℝ ⊗ X_*(A₀)`. -/
def characterForm (α : characterLattice A₀) : ℝ ⊗[ℤ] cocharacterLattice A₀ →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ).toLinearMap ∘ₗ
    (latticePairing A₀ α).baseChange ℝ

/-- On a pure tensor `1 ⊗ ν`, `characterForm α` is the pairing `⟨α, ν⟩`. -/
theorem characterForm_tmul (α : characterLattice A₀) (ν : cocharacterLattice A₀) :
    characterForm α (1 ⊗ₜ ν) = (latticePairing A₀ α ν : ℝ) := by
  simp [characterForm]

/-- Every relative root `α` of `A₀` is represented by a vector `a` of `R` in the realized
subspace: `⟪a, ν⟫ = ⟨α, ν⟩` for every cocharacter `ν` of `A₀`. -/
theorem exists_mem_of_mem_relativeRoots (Rr : RootRealization i R) {α : characterLattice A₀}
    (hα : α ∈ relativeRoots i) :
    ∃ a ∈ R, a ∈ Rr.space ∧
      ∀ ν : cocharacterLattice A₀, ⟪a, Rr.vector ν⟫ = (latticePairing A₀ α ν : ℝ) := by
  let φ : Rr.space →ₗ[ℝ] ℝ := characterForm α ∘ₗ Rr.equiv.symm.toLinearMap
  let a₀ : Rr.space :=
    (InnerProductSpace.toDual ℝ Rr.space).symm (LinearMap.toContinuousLinearMap φ)
  have ha : ∀ ν : cocharacterLattice A₀,
      ⟪(a₀ : E), Rr.vector ν⟫ = (latticePairing A₀ α ν : ℝ) := by
    intro ν
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Rr.space)
      (x := Rr.equiv (1 ⊗ₜ ν)) (y := LinearMap.toContinuousLinearMap φ)
    rw [Submodule.coe_inner] at h
    rw [vector, h]
    simp [φ, characterForm_tmul]
  exact ⟨a₀, (Rr.roots a₀).2 (Or.inr ⟨a₀.2, α, hα, ha⟩), a₀.2, ha⟩

/-- For a split torus `f : A ⟶ A₀` and cocharacters `ν`, `ν'` of `A` such that `ν'` is regular
for the roots of the Levi subgroup of the face of `ν`, the cocharacter `n • ν + ν'` is generic
for `A` for some `n > 0`: it pairs nontrivially with every relative root of `A`. -/
theorem exists_isGenericCocharacter_combination [LocallyOfFiniteType G.X.hom]
    (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (hA : IsSplitTorus A.toGrp) (f : A ⟶ A₀) (ν ν' : cocharacterLattice A)
    (hν' : IsRegular (leviRoots R (posSet R (Rr.vector (ν ≫ f)))) (Rr.subtorusSpace f)
      (Rr.vector (ν' ≫ f))) :
    ∃ n : ℕ, 0 < n ∧
      IsGenericCocharacter (CommGroupScheme.groupHom f ≫ i) ((n : ℤ) • ν + ν') := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ a ∈ R, |⟪a, Rr.vector (ν' ≫ f)⟫|)
  have hpos : 0 < N := by
    have h0 : (0 : ℝ) ≤ ∑ a ∈ R, |⟪a, Rr.vector (ν' ≫ f)⟫| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact_mod_cast h0.trans_lt hN
  refine ⟨N, hpos, fun β hβ => ?_⟩
  obtain ⟨hβ0, α, hα, rfl⟩ := (mem_roots_comp_iff Rr.split hA f i β).1 hβ
  obtain ⟨a, haR, -, ha⟩ := Rr.exists_mem_of_mem_relativeRoots hα
  have hpair : ∀ c : cocharacterLattice A,
      latticePairing A (f ≫ α) c = latticePairing A₀ α (c ≫ f) := by
    intro c
    rw [latticePairing_apply, latticePairing_apply, Category.assoc]
  have hy : |(latticePairing A₀ α (ν' ≫ f) : ℝ)| < N := by
    rw [← ha]
    exact (Finset.single_le_sum (f := fun b => |⟪b, Rr.vector (ν' ≫ f)⟫|)
      (fun b _ => abs_nonneg _) haR).trans_lt hN
  have hy' : |latticePairing A₀ α (ν' ≫ f)| < (N : ℤ) := by
    exact_mod_cast hy
  rw [map_add, map_zsmul, hpair, hpair, smul_eq_mul]
  by_cases hx : latticePairing A₀ α (ν ≫ f) = 0
  · rw [hx, mul_zero, zero_add]
    have hax : ⟪a, Rr.vector (ν ≫ f)⟫ = 0 := by
      rw [ha, hx, Int.cast_zero]
    have hlevi : a ∈ leviRoots R (posSet R (Rr.vector (ν ≫ f))) := by
      classical
      unfold leviRoots
      rw [Finset.mem_filter]
      refine ⟨haR, fun h => ?_, fun h => ?_⟩
      · unfold posSet at h
        rw [Finset.mem_filter, hax] at h
        exact lt_irrefl _ h.2
      · unfold posSet at h
        rw [Finset.mem_filter, inner_neg_left, hax, neg_zero] at h
        exact lt_irrefl _ h.2
    have hres : restrictedRoot (Rr.subtorusSpace f) a ≠ 0 := by
      intro h0
      rw [restrictedRoot_eq_zero_iff_forall_inner] at h0
      apply hβ0
      apply hA.isPerfPair_latticePairing.bijective_left.1
      ext c
      have h1 := h0 _ (Rr.vector_mem_subtorusSpace f c)
      rw [ha] at h1
      rw [map_zero, LinearMap.zero_apply, hpair]
      exact_mod_cast h1
    have h2 := hν'.2 a hlevi hres
    rw [ha] at h2
    exact_mod_cast h2
  · intro h
    have hNx : (N : ℤ) ≤ |(N : ℤ) * latticePairing A₀ α (ν ≫ f)| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
      exact le_mul_of_one_le_right (Int.natCast_nonneg N) (Int.one_le_abs hx)
    have heq : (N : ℤ) * latticePairing A₀ α (ν ≫ f) = -latticePairing A₀ α (ν' ≫ f) := by
      linarith
    rw [heq, abs_neg] at hNx
    exact absurd hy' (not_lt.2 hNx)

end RootRealization

namespace LeviCover

/-- On a commutative group scheme `A`, the image of any cocharacter centralizes the image of any
other one. -/
private theorem range_groupHom_comp_le_centralizer {S : Scheme.{u}} {A : CommGroupScheme S}
    {G : GroupScheme S} (j : A.toGrp ⟶ G) (ν τ : cocharacterLattice A) :
    SubgroupFunctor.range (CommGroupScheme.groupHom τ ≫ j) ≤
      Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ j) :=
  (SubgroupFunctor.range_comp_le _ j).trans (range_le_centralizer_groupHom_comp j ν)

/-- The cocharacter `n • ν + τ` of `A`, followed by `j`, is the combination
`t ↦ (ν ≫ j)(t)ⁿ (τ ≫ j)(t)`. -/
private theorem groupHom_zsmul_add_comp {S : Scheme.{u}} {A : CommGroupScheme S}
    {G : GroupScheme S} (j : A.toGrp ⟶ G) (ν τ : cocharacterLattice A) (n : ℤ) :
    CommGroupScheme.groupHom (n • ν + τ) ≫ j =
      Dynamic.cocharacterCombination (CommGroupScheme.groupHom ν ≫ j)
        (CommGroupScheme.groupHom τ ≫ j) (range_groupHom_comp_le_centralizer j ν τ) n := by
  apply hom_ext_points
  intro U t
  rw [Dynamic.comp_cocharacterCombination]
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [comp_groupHom_add, comp_groupHom_zsmul, MonObj.mul_comp]
  congr 1
  simp only [GrpObj.zpow_comp]

end LeviCover

section Lift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E} {Cv : CentralizerCover L} {FLv : FaceLevi Rr V Q}

/-- For a cocharacter `ν'` of `A_R` regular for the roots of `L_Q`, some cocharacter `νs` of
`R_sc` has centralizer `R_sc` in `L_sc`, and `L_sc ⟶ L_Q` maps the dynamic unipotent subgroup
of `νs` in `L_sc` into the unipotent radical `U_{L_Q}(ν')` of the chamber of `ν'`. -/
theorem FaceCover.exists_cocharacter (FC : FaceCover Cv FLv) (ν' : cocharacterLattice V.torus)
    (hν' : IsRegular (leviRoots R Q) (Rr.subtorusSpace V.f) (Rr.vector (ν' ≫ V.f))) :
    ∃ νs : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Cv.leviSc,
      (Dynamic.centralizer (νs ≫ FC.rS)).IsRepresentedBy FC.rS ∧
      Dynamic.unipotent (νs ≫ FC.rS) ≤
        (Dynamic.unipotent (CommGroupScheme.groupHom ν' ≫ V.fM ≫ FLv.rL)).comap FC.π := by
  have hG := Cv.isCover.isConnectedReductive
  have : Smooth P.D.X.hom := hG.smooth
  have : ConnectedSpace P.D.X.left := hG.connectedSpace
  have : IsAffine P.D.X.left := isAffine_of_isAffineHom P.D.X.hom
  rw [← FLv.face] at hν'
  obtain ⟨n, -, hgen⟩ := Rr.exists_isGenericCocharacter_combination V.split V.f FLv.ν ν' hν'
  let j₀ := CommGroupScheme.groupHom V.f ≫ i₀
  have hr : (Dynamic.centralizer (CommGroupScheme.groupHom ((n : ℤ) • FLv.ν + ν') ≫ j₀)).IsRepresentedBy
      (L.l ≫ L.p) := by
    rw [IsSplitTorus.dynamicCentralizer_eq_torusCentralizer V.split j₀ _ hgen]
    exact V.centralizer
  obtain ⟨νs, hνZ, hνU⟩ := CoverPreimage.exists_preimage_cocharacter Cv.isCover _ hr Cv.representsR
  have : Mono FC.incl.hom.hom := FC.represents.1
  refine ⟨νs, ?_, ?_⟩
  · rw [Dynamic.centralizer_eq_comap_of_mono (νs ≫ FC.rS) FC.incl, Category.assoc, FC.inLevi]
    exact FC.represents.comap_of_comp hνZ FC.rS FC.inLevi
  · refine (Dynamic.unipotent_le_comap (νs ≫ FC.rS) FC.π).trans
      (SubgroupFunctor.comap_mono (le_of_eq ?_))
    have hc : IsClosedSubgroup FLv.incl :=
      Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ FLv.represents
    rw [Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ FLv.incl hc,
      Dynamic.unipotent_eq_comap_of_isClosedSubgroup
        (CommGroupScheme.groupHom ν' ≫ V.fM ≫ FLv.rL) FLv.incl hc]
    have e1 : ((νs ≫ FC.rS) ≫ FC.π) ≫ FLv.incl = νs ≫ Cv.iR ≫ Cv.πD ≫ Cv.d := by
      simp only [Category.assoc, FC.map]
      rw [← Category.assoc FC.rS, FC.inLevi]
    have e2 : (CommGroupScheme.groupHom ν' ≫ V.fM ≫ FLv.rL) ≫ FLv.incl =
        CommGroupScheme.groupHom ν' ≫ j₀ := by
      simp only [Category.assoc, FLv.inLevi, V.inLevi, j₀]
    rw [e1, e2, hνU, LeviCover.groupHom_zsmul_add_comp j₀ FLv.ν ν' n]
    have key := Dynamic.centralizer_inf_unipotent_combination
      (CommGroupScheme.groupHom FLv.ν ≫ j₀) (CommGroupScheme.groupHom ν' ≫ j₀)
      (LeviCover.range_groupHom_comp_le_centralizer j₀ FLv.ν ν') n
    have hrange : SubgroupFunctor.range FLv.incl ≤
        Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫ j₀) := by
      rw [FLv.represents.2]
      exact le_rfl
    apply SubgroupFunctor.ext
    intro Y
    apply Subgroup.ext
    intro x
    have hx : x ≫ FLv.incl.hom.hom ∈
        (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫ j₀)).carrier Y :=
      hrange Y (SubgroupFunctor.mem_range.2 ⟨x, rfl⟩)
    rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap]
    constructor
    · intro h
      have h' : x ≫ FLv.incl.hom.hom ∈ (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫ j₀) ⊓
          Dynamic.unipotent (Dynamic.cocharacterCombination _ _
            (LeviCover.range_groupHom_comp_le_centralizer j₀ FLv.ν ν') n)).carrier Y := ⟨hx, h⟩
      rw [key] at h'
      exact h'.2
    · intro h
      have h' : x ≫ FLv.incl.hom.hom ∈ (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫ j₀) ⊓
          Dynamic.unipotent (CommGroupScheme.groupHom ν' ≫ j₀)).carrier Y := ⟨hx, h⟩
      rw [← key] at h'
      exact h'.2

end Lift

end Langlands.Endoscopy.Weighted
