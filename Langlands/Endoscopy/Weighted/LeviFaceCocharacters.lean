import Langlands.Endoscopy.Weighted.CentralizerFace
import Langlands.GroupScheme.IntegralModel.DynamicCentralizer
import Langlands.GroupScheme.IntegralModel.GenericCommutativity
import Langlands.GroupScheme.Torus.CommutativeReductive
import Langlands.GroupScheme.Reductive.SimplyConnectedCentralizerDerived
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.Dynamic.CommutingRefinements
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.RelativeLevi.SplitTorusContainment
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.IntegralModel.TorusCocharacterStatement
import Langlands.GroupScheme.Rational.SplitTorusRootNegationStatement

/-! # Cocharacters of the torus of a Levi face of the connected centralizer -/

noncomputable section

universe u v w w'

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.GroupScheme

/-- On a commutative group scheme `A`, the image of any cocharacter centralizes the image of any
other one. -/
theorem range_groupHom_comp_le_centralizer {S : Scheme.{u}} {A : CommGroupScheme S}
    {G : GroupScheme S} (j : A.toGrp ⟶ G) (ν τ : cocharacterLattice A) :
    SubgroupFunctor.range (CommGroupScheme.groupHom τ ≫ j) ≤
      Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ j) := by
  intro U x hx
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.1 hx
  apply range_le_centralizer_groupHom_comp j ν
  exact SubgroupFunctor.mem_range.2 ⟨t ≫ (CommGroupScheme.groupHom τ).hom.hom, by
    rw [Grp.comp_hom_hom, Category.assoc]⟩

/-- The cocharacter `n ν + τ` of a commutative group scheme, followed by `j`, is the
combination `χⁿ τ` of `χ = ν ≫ j` and `τ ≫ j`. -/
theorem groupHom_zsmul_add_comp {S : Scheme.{u}} {A : CommGroupScheme S}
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

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the relative roots of the torus of a root realization are stable under negation, so is
the realized set `R`. -/
theorem RootRealization.neg_mem {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : A₀.toGrp ⟶ G} {R : Finset E} (Rr : RootRealization i R)
    (hneg : ∀ χ ∈ relativeRoots i, -χ ∈ relativeRoots i) : ∀ α ∈ R, -α ∈ R := by
  intro α hα
  rcases (Rr.roots α).1 hα with hp | ⟨hs, χ, hχ, hpair⟩
  · exact (Rr.roots _).2 (Or.inl (Rr.padRoots.neg_mem hp))
  · refine (Rr.roots _).2 (Or.inr ⟨Rr.space.neg_mem hs, -χ, hneg χ hχ, fun ν => ?_⟩)
    rw [inner_neg_left, hpair ν, map_neg, LinearMap.neg_apply, Int.cast_neg]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}

/-- The connected centralizer `D` is connected reductive: it is the generic fibre of the
reductive model of a `CentralizerModel`. -/
theorem CentralizerModel.isConnectedReductive (C : CentralizerModel P) :
    IsConnectedReductive P.D :=
  IsConnectedReductive.of_iso C.model.genericIso.symm
    (C.reductive.isConnectedReductive_baseChange (Spec.algebraMap ↥𝒪[F] F))

/-- The cocharacters of the torus `A_R` of a `LeviTorus` of a `CentralizerLevi` land in the
maximal torus `T*` of the `CentralizerModel`: `A_R` centralizes `T*`, whose centralizer in `D`
is `T*` itself. -/
theorem CentralizerLevi.range_le_range_torus {C : CentralizerModel P} (L : CentralizerLevi C)
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
    {Rr : RootRealization i₀ R} (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)) :
    SubgroupFunctor.range (CommGroupScheme.groupHom V.f ≫ i₀) ≤ SubgroupFunctor.range C.t := by
  rw [← maximalTorusCentralizer F P.D C.isConnectedReductive C.torus C.t C.maximal.1]
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
  rw [mem_torusCentralizer]
  intro W a s
  have hs : s ≫ C.t.hom.hom ∈
      (torusCentralizer (CommGroupScheme.groupHom V.f ≫ i₀)).carrier W := by
    rw [← V.centralizer.2]
    exact SubgroupFunctor.mem_range.2 ⟨s ≫ L.tR.hom.hom, by
      rw [← L.torus]
      simp only [Grp.comp_hom_hom, Category.assoc]⟩
  have hc := (mem_torusCentralizer _).1 hs W (𝟙 _) (a ≫ y)
  rw [Category.id_comp] at hc
  rw [← Category.assoc]
  exact hc.symm

/-- **Integral cocharacters of `A_R`.** Granting that cocharacters of tori extend over the
integers (`IntegralModel.TorusModelCocharacterStatement`), every cocharacter `ν ≫ f` of `A₀`
coming from the torus `A_R` of a `LeviTorus` is the generic fibre of a cocharacter of the
reductive model of `D`. -/
theorem CentralizerLevi.exists_integral_cocharacter
    (hI1 : IntegralModel.TorusModelCocharacterStatement.{u}) {C : CentralizerModel P}
    (L : CentralizerLevi C) {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E} {Rr : RootRealization i₀ R}
    (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)) (ν : cocharacterLattice V.torus) :
    ∃ χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ C.model.group,
      Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ ≫ C.model.genericIso.hom =
        CommGroupScheme.groupHom (ν ≫ V.f) ≫ i₀ := by
  have := C.maximal.1.2.1.mono_overHom
  obtain ⟨ζ, hζ⟩ := RelativeLevi.exists_cocharacter_lift_of_torus_range_le C.t V.torus
    (CommGroupScheme.groupHom V.f ≫ i₀) ν (L.range_le_range_torus V)
  let T' : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) :=
    { X := C.torusModel.group.X, comm := IntegralModel.isCommMonObj_group C.torusModel }
  have hT : RelativeTorus.IsTorus C.torusModel.group :=
    relativeTorus_of_commutative_reductive T' C.torusReductive
  obtain ⟨χ, hχ⟩ := hI1 F C.torus.toGrp C.torusModel hT ζ
  refine ⟨χ ≫ C.torusIntegral.hom, ?_⟩
  have hg := C.torusIntegral.generic_comm
  have hc : CommGroupScheme.groupHom (ν ≫ V.f) =
      CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V.f := rfl
  unfold Dynamic.baseChangeCocharacter at hχ ⊢
  simp only [Category.assoc] at hχ
  rw [Functor.map_comp, Category.assoc, Category.assoc, hg, reassoc_of% hχ, hζ, hc,
    Category.assoc]

/-- **A reductive model of the Levi subgroup of a face.** Let `χ` be a cocharacter of the
reductive model of `D` whose generic fibre is the cocharacter `ν ≫ f` of `A₀` defining the Levi
subgroup `L_Q` of a `FaceLevi`. The integral dynamic centralizer of `χ` is a reductive model of
`L_Q` whose integral points are the points of `L_Q(F)` that are integral in `D`. -/
theorem FaceLevi.exists_model {C : CentralizerModel P} {L : CentralizerLevi C}
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
    {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
    {Q : Finset E} (FLv : FaceLevi Rr V Q)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ C.model.group)
    (hχ : Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ ≫ C.model.genericIso.hom =
      CommGroupScheme.groupHom (FLv.ν ≫ V.f) ≫ i₀) :
    ∃ Z : LocalFieldIntegralModel F FLv.group, IsReductive Z.group ∧
      Z.integralPoints = C.model.integralPoints.comap (rationalPoints.map FLv.incl) := by
  have : Smooth C.model.group.X.hom := C.reductive.smooth
  have : IsAffine C.model.group.X.left := isAffine_of_isAffineHom C.model.group.X.hom
  have hp : IsClosedSubgroup FLv.incl :=
    Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ FLv.represents
  have hrep := FLv.represents
  rw [← hχ] at hrep
  have hχ' : SubgroupFunctor.range (FLv.incl ≫ C.model.genericIso.inv) =
      Dynamic.centralizer (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ) :=
    (hrep.comp_iso C.model.genericIso.symm).2.trans
      (Dynamic.centralizer_eq_comap_of_iso _ C.model.genericIso).symm
  let φ := IntegralModel.DynamicCentralizer.inclusion C.model χ FLv.incl hp hχ'
  refine ⟨IntegralModel.DynamicCentralizer.model C.model χ FLv.incl hp hχ', ?_, ?_⟩
  · have hj : (torusCentralizer χ).IsRepresentedBy (Dynamic.Affine.centralizerHom χ) := by
      rw [torusCentralizer_gm_eq_dynamicCentralizer]
      exact Dynamic.Affine.isRepresentedBy_centralizerHom χ
    exact isReductive_splitTorusCentralizer_overRing χ isSplitTorus_gm _ hj C.reductive
      (Dynamic.Affine.isClosedSubgroup_centralizerHom χ)
      (Dynamic.smooth_affineCentralizer_overRing χ inferInstance)
  · ext ℓ
    exact ⟨fun h => φ.map_mem_integralPoints h, fun h => φ.mem_integralPoints_of_map_mem
      (IntegralModel.DynamicCentralizer.isClosedSubgroup_inclusion C.model χ FLv.incl hp hχ') h⟩

end Langlands.Endoscopy.Weighted
