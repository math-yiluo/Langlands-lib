import Langlands.Geometry.Building.KPMoyPrasadRootComparison
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof
import Langlands.GroupScheme.Dilatation.StructureProof
import Langlands.GroupScheme.Rational.RootSubgroupRealizationProof
import Langlands.GroupScheme.Rational.StandardLeviLieWeights
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # The tangent lattice of a closed integral factor -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {M : IntegralModel R K G} {N : IntegralModel R K H} {f : G ⟶ H}

private theorem specMap_dominant_of_injective {A C : CommRingCat.{u}} (g : A ⟶ C)
    (hg : Function.Injective g) : IsSchemeTheoreticallyDominant (Spec.map g) := by
  constructor
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
  change RingHom.ker (Spec.map g).appTop.hom = ⊥
  rw [← RingHom.injective_iff_ker_eq_bot]
  intro x y heq
  have h : (Scheme.ΓSpecIso A).hom x = (Scheme.ΓSpecIso A).hom y := by
    apply hg
    change ((Scheme.ΓSpecIso A).hom ≫ g) x = ((Scheme.ΓSpecIso A).hom ≫ g) y
    rw [← Scheme.ΓSpecIso_naturality g]
    exact congrArg (fun z => (Scheme.ΓSpecIso C).hom z) heq
  have h' := congrArg (fun z => (Scheme.ΓSpecIso A).inv z) h
  simpa only [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] using h'

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem exists_integral_tangent_of_generic_factor
    (φ : M.Hom N f) [IsClosedImmersion φ.hom.hom.hom.left] (Y : N.LieModule)
    (X : Additive (lieKernel M.group K))
    (hX : Lie.targetMapLinear φ.hom K X =
      lieKernelMapLinear N.group (Algebra.ofId R K) Y) :
    ∃ Z : M.LieModule, Lie.targetMapLinear φ.hom (CommRingCat.of R) Z = Y := by
  let e := GeneralLinear.DualNumber.coefficientAlgMap
    (R := CommRingCat.of R) (Algebra.ofId R K)
  let d := (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom e).op
  let j := φ.hom.hom.hom
  have hd : IsSchemeTheoreticallyDominant d.left := by
    change IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom e.toRingHom))
    apply specMap_dominant_of_injective
    intro x y h
    apply TrivSqZeroExt.ext
    · exact IsFractionRing.injective R K (congrArg TrivSqZeroExt.fst h)
    · exact IsFractionRing.injective R K (congrArg TrivSqZeroExt.snd h)
  have hcomp : X.toMul.val.left ≫ j.left = d.left ≫ Y.toMul.val.left :=
    congrArg (fun z : Additive (lieKernel N.group K) => z.toMul.val.left) hX
  have hj : j.left.ker ≤ Y.toMul.val.left.ker := by
    have h := X.toMul.val.left.le_ker_comp j.left
    rwa [hcomp, Scheme.Hom.ker_comp, hd.ker_eq_bot, Scheme.IdealSheafData.map_bot] at h
  let z := IsClosedImmersion.lift j.left Y.toMul.val.left hj
  have hz : z ≫ j.left = Y.toMul.val.left := IsClosedImmersion.lift_fac _ _ _
  let Z : Lie.AffinePoints M.group (DualNumber R) := Over.homMk z (by
    rw [← Over.w j, ← Category.assoc, hz, Over.w])
  have hZ : Z ≫ j = Y.toMul.val := Over.OverMorphism.ext hz
  have : Mono j := Over.mono_of_mono_left _
  refine ⟨Additive.ofMul ⟨Z, mem_lieKernel_of_comp φ.hom Z ?_⟩, ?_⟩
  · rw [hZ]
    exact Y.toMul.property
  · apply Additive.toMul.injective
    exact Subtype.ext hZ

private theorem genericLieEquiv_naturality (φ : M.Hom N f)
    (X : Additive (lieKernel M.group K)) :
    N.genericLieEquiv (Lie.targetMapLinear φ.hom K X) =
      GenericLie.map R f (M.genericLieEquiv X) := by
  obtain ⟨Z, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv R K M.group K).surjective X
  simp only [genericLieEquiv, LinearEquiv.trans_apply, Hom.kernelBaseChange_symm_target,
    LinearEquiv.symm_apply_apply, GenericLie.map_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  change (Z.toMul.val ≫ ((GroupScheme.baseChange (Spec.algebraMap R K)).map φ.hom).hom.hom) ≫
      N.genericIso.hom.hom.hom = (Z.toMul.val ≫ M.genericIso.hom.hom.hom) ≫ f.hom.hom
  rw [Category.assoc, Category.assoc]
  congr 1
  exact congrArg (fun g => g.hom.hom) φ.generic_comm

/-- The image of the tangent lattice of a closed integral factor is the
intersection of the ambient lattice with the generic tangent image. -/
theorem Hom.map_lieLattice_eq_inf (φ : M.Hom N f)
    [IsClosedImmersion φ.hom.hom.hom.left] :
    M.lieLattice.map (GenericLie.map R f) =
      N.lieLattice ⊓ LinearMap.range (GenericLie.map R f) := by
  refine le_antisymm (le_inf φ.map_lieLattice_le ?_) ?_
  · rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  · rintro w ⟨⟨Y, rfl⟩, v, hv⟩
    obtain ⟨X, rfl⟩ := M.genericLieEquiv.surjective v
    have hX : Lie.targetMapLinear φ.hom K X =
        lieKernelMapLinear N.group (Algebra.ofId R K) Y := by
      apply N.genericLieEquiv.injective
      rw [genericLieEquiv_naturality, hv, lieMap_apply]
    obtain ⟨Z, hZ⟩ := exists_integral_tangent_of_generic_factor φ Y X hX
    exact ⟨M.lieMap Z, ⟨Z, rfl⟩, (φ.lieMap_naturality Z).symm.trans (congrArg N.lieMap hZ)⟩

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

set_option maxHeartbeats 1600000 in
/-- The generic Lie image of a root representative is its positive root weight span. -/
theorem range_genericLie_map_root (a : relativeRoots B.i)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j) :
    LinearMap.range (GenericLie.map O j) = B.rootLieSpace a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hLie⟩ :=
    rootSubgroupRealization K H B.isConnectedReductive B.S B.i B.isMaximalSplitTorus a.1 a.2
  ext Y
  change (∃ X, GenericLie.map O j X = Y) ↔
    GenericLie.equiv O H Y ∈ positiveWeightSpan B.i a.1
  rw [← hLie, ← hj.mem_range_lieKernelHomLinear]
  change _ ↔ ∃ X, Lie.targetMapLinear j _ X = GenericLie.equiv O H Y
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨GenericLie.equiv O U X, by rw [GenericLie.map_apply, LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨X, hX⟩
    exact ⟨(GenericLie.equiv O U).symm X, by
      rw [GenericLie.map_apply, LinearEquiv.apply_symm_apply, hX, LinearEquiv.symm_apply_apply]⟩

omit [IsAffineHom H.X.hom] in
/-- Inclusion of the ambient integral point images gives a model map
whenever the generic factorization is through a represented subgroup. -/
theorem exists_modelHom_of_integralPoints_map_le {U V : GroupScheme
    (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] [IsAffineHom V.X.hom]
    {j : U ⟶ H} {i : V ⟶ H} (hi : Mono i.hom.hom) (f : U ⟶ V) (hf : f ≫ i = j)
    {P : IntegralModel O K U} {Q : IntegralModel O K V} (hP : P.IsSmooth)
    (h : P.integralPoints.map (rationalPoints.map j) ≤ Q.integralPoints.map (rationalPoints.map i)) :
    Nonempty (P.Hom Q f) := by
  have hpts : ∀ g ∈ P.integralPoints, rationalPoints.map f g ∈ Q.integralPoints := by
    intro g hg
    obtain ⟨q, hq, heq⟩ := h (show rationalPoints.map j g ∈ _ from ⟨g, hg, rfl⟩)
    have hcomp : rationalPoints.map i q =
        rationalPoints.map i (rationalPoints.map f g) := by
      rw [heq, ← hf]
      rfl
    have hq' := hi.right_cancellation _ _ hcomp
    rw [← hq']
    exact hq
  exact IntegralModel.fixedField_hasSmoothHomExtension
    IntegralModel.smoothHomExtension F U V f P Q hP hpts

/-- Inclusion of the integral point images induces inclusion of the ambient
Lie lattices along the same generic factorization. -/
theorem compare_lie_images_of_integralPoints_le {U V : GroupScheme
    (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] [IsAffineHom V.X.hom]
    {j : U ⟶ H} {i : V ⟶ H} (hi : Mono i.hom.hom) (f : U ⟶ V) (hf : f ≫ i = j)
    {P : IntegralModel O K U} {Q : IntegralModel O K V} (hP : P.IsSmooth)
    (h : P.integralPoints.map (rationalPoints.map j) ≤ Q.integralPoints.map (rationalPoints.map i)) :
    P.lieLattice.map (GenericLie.map O j) ≤ Q.lieLattice.map (GenericLie.map O i) := by
  obtain ⟨φ⟩ := exists_modelHom_of_integralPoints_map_le hi f hf hP h
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨GenericLie.map O f y, φ.map_lieLattice_le ⟨y, hy, rfl⟩, by
    rw [← GenericLie.map_comp, hf]⟩

set_option maxHeartbeats 2400000 in
/-- Any smooth representative of the depth block gives its Lie intersection
inside the ambient group. -/
theorem map_lieLattice_eq_moyPrasadRootBlockLie (a : B.IndivisibleRoot) (t : ℝ≥0)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (P : IntegralModel O K U) (hP : P.IsSmooth)
    (hPpts : P.integralPoints.map (rationalPoints.map j) = B.rootBlockSubgroup x t a.1) :
    P.lieLattice.map (GenericLie.map O j) = B.moyPrasadRootBlockLie hT x a t := by
  let e := unramifiedMoyPrasadModel F H B hT x t
  obtain ⟨V, i, N, φ, _, _, hN, hφ, _⟩ := e.choose_spec.2.2.2
  obtain ⟨hi, hpts⟩ := hN a.1
  obtain ⟨hNs, _, hcl⟩ := hφ (some a.1)
  let Q := N (some a.1)
  let k := i (some a.1)
  let : IsAffineHom (V (some a.1)).X.hom := Q.generic_isAffineHom
  let : IsClosedImmersion (φ (some a.1)).hom.hom.hom.left := hcl
  have hQpts : Q.integralPoints.map (rationalPoints.map k) = B.rootBlockSubgroup x t a.1 := by
    change _ = Subgroup.closure (B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.1)
    rw [← hpts, Subgroup.closure_eq]
  have hsame := hPpts.trans hQpts.symm
  have hmaps : P.lieLattice.map (GenericLie.map O j) = Q.lieLattice.map (GenericLie.map O k) :=
    le_antisymm
      (compare_lie_images_of_integralPoints_le hi.1 _ (hj.isoOfIsRepresentedBy_hom_comp hi)
        hP hsame.le)
      (compare_lie_images_of_integralPoints_le hj.1 _ (hi.isoOfIsRepresentedBy_hom_comp hj)
        hNs hsame.ge)
  rw [hmaps, (φ (some a.1)).map_lieLattice_eq_inf, B.range_genericLie_map_root a.1 hi]
  rfl

/-- The level lattice of a smooth representative is the depth-block Lie
intersection whenever its congruence subgroup is the given depth block. -/
theorem map_lieLatticeAt_eq_moyPrasadRootBlockLie (a : B.IndivisibleRoot) (t : ℝ≥0)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (P : IntegralModel O K U) (hP : P.IsSmooth) (n : ℕ+)
    (hn : (P.congruenceSubgroupAt n).map (rationalPoints.map j) = B.rootBlockSubgroup x t a.1) :
    (P.lieLatticeAt n).map (GenericLie.map O j) = B.moyPrasadRootBlockLie hT x a t := by
  let : IsDiscreteValuationRing O := (fixedFieldIntegers_strictHenselian F).1
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hs := IntegralModel.dilatationStructure.2 O K U P π hπ hP n
  rw [P.congruenceModel_coe_pnat] at hs
  rw [← P.integralPoints_positiveCongruenceModel hπ] at hn
  exact (congrArg (Submodule.map (GenericLie.map O j))
      (P.positiveCongruenceModel_lieLattice hπ n)).symm.trans
    (B.map_lieLattice_eq_moyPrasadRootBlockLie hT x a t hj _ hs.1 hn)

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
