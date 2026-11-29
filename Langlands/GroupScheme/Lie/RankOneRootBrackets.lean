import Langlands.GroupScheme.Lie.SpecialLinearRootBracket
import Langlands.GroupScheme.Reductive.RootLieLineFromCentralCover
import Langlands.GroupScheme.Reductive.RankOneCentralCoverProof
import Langlands.GroupScheme.Reductive.AffineRootLieDerivative

/-! # Normalized opposite root vectors from rank-one central covers -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

open Langlands.GroupScheme.Lie

namespace RankOneCentralCover

variable {k : Type u} [Field k]

local notation "Base" => CommRingCat.of k
local notation "SL" => SpecialLinear.groupScheme (Fin 2) Base
local notation "D" => splitTorus.commGroupScheme (Spec Base) (ULift (Fin 1))
local notation "d" => SpecialLinear.FinSucc.diagonalTorus 1 Base

section Product

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000

private abbrev leftInclusion (A : GroupScheme (Spec Base))
    (centralTorus : CommGroupScheme (Spec Base)) : A ⟶ A ⊗ centralTorus.toGrp :=
  lift (𝟙 A) (1 : A ⟶ centralTorus.toGrp)

private theorem targetMapLinear_fst_leftInclusion
    {A : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom A.X.hom]
    (centralTorus : CommGroupScheme (Spec Base)) [IsAffineHom (A ⊗ centralTorus.toGrp).X.hom]
    (x : Additive (lieKernel A k)) :
    targetMapLinear (R := Base) (fst A centralTorus.toGrp) k
        (targetMapLinear (R := Base) (leftInclusion (k := k) A centralTorus) k x) = x := by
  unfold leftInclusion
  rw [← LinearMap.comp_apply, ← targetMapLinear_comp, lift_fst,
    targetMapLinear_id, LinearMap.id_apply]

private theorem targetMapLinear_snd_leftInclusion
    {A : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom A.X.hom]
    (centralTorus : CommGroupScheme (Spec Base)) [IsAffineHom centralTorus.toGrp.X.hom]
    [IsAffineHom (A ⊗ centralTorus.toGrp).X.hom]
    (x : Additive (lieKernel A k)) :
    targetMapLinear (R := Base) (snd A centralTorus.toGrp) k
        (targetMapLinear (R := Base) (leftInclusion (k := k) A centralTorus) k x) = 0 := by
  unfold leftInclusion
  rw [← LinearMap.comp_apply, ← targetMapLinear_comp, lift_snd]
  apply Additive.toMul.injective
  apply Subtype.ext
  change x.toMul.val ≫ (1 : A.X ⟶ centralTorus.X) = 1
  exact MonObj.comp_one _

private theorem lieKernel_product_ext
    {A : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom A.X.hom]
    (centralTorus : CommGroupScheme (Spec Base)) [IsAffineHom centralTorus.toGrp.X.hom]
    [IsAffineHom (A ⊗ centralTorus.toGrp).X.hom] {B : Type u} [CommRing B] [Algebra k B]
    {x y : Additive (lieKernel (A ⊗ centralTorus.toGrp) B)}
    (h₁ : targetMapLinear (R := Base) (fst A centralTorus.toGrp) B x =
      targetMapLinear (R := Base) (fst A centralTorus.toGrp) B y)
    (h₂ : targetMapLinear (R := Base) (snd A centralTorus.toGrp) B x =
      targetMapLinear (R := Base) (snd A centralTorus.toGrp) B y) :
    x = y := by
  refine Additive.toMul.injective (Subtype.ext ?_)
  apply (productPointsEquiv A centralTorus.toGrp _).injective
  apply Prod.ext
  · exact congrArg (fun z : Additive (lieKernel A B) => z.toMul.val) h₁
  · exact congrArg (fun z : Additive (lieKernel centralTorus.toGrp B) => z.toMul.val) h₂

private theorem mem_weightSpace_leftInclusion
    {A : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom A.X.hom]
    (centralTorus : CommGroupScheme (Spec Base)) [IsAffineHom centralTorus.toGrp.X.hom]
    [IsAffineHom (A ⊗ centralTorus.toGrp).X.hom]
    {T₀ : CommGroupScheme (Spec Base)} (j : T₀.toGrp ⟶ A)
    {root : characterLattice T₀} {x : Additive (lieKernel A k)}
    (hx : x ∈ weightSpace j root) :
    targetMapLinear (R := Base) (leftInclusion (k := k) A centralTorus) k x ∈
      weightSpace (j ⊗ₘ 𝟙 centralTorus.toGrp) (CommGroupScheme.prodFst T₀ centralTorus ≫ root) := by
  let p := fst A centralTorus.toGrp
  let S := CommGroupScheme.prod T₀ centralTorus
  let jS : S.toGrp ⟶ A ⊗ centralTorus.toGrp := j ⊗ₘ 𝟙 centralTorus.toGrp
  let r := CommGroupScheme.prodFst T₀ centralTorus
  have hproj : jS ≫ p = CommGroupScheme.groupHom r ≫ j :=
    tensorHom_fst j (𝟙 centralTorus.toGrp)
  intro B _ _ t
  have hpoint : (t ≫ jS.hom.hom) ≫ p.hom.hom =
      (t ≫ (CommGroupScheme.groupHom r).hom.hom) ≫ j.hom.hom := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun f : S.toGrp ⟶ A => t ≫ f.hom.hom) hproj
  change adjoint (A ⊗ centralTorus.toGrp) B (t ≫ jS.hom.hom) _ = _
  apply lieKernel_product_ext centralTorus
  · rw [lieKernelHomLinear_adjoint (R := Base) p, LinearMap.map_smul, lieKernelHomLinear_map (R := Base) p,
      targetMapLinear_fst_leftInclusion, hpoint, characterValue_comp]
    exact hx B _
  · rw [lieKernelHomLinear_adjoint (R := Base) (snd A centralTorus.toGrp),
      LinearMap.map_smul, lieKernelHomLinear_map (R := Base) (snd A centralTorus.toGrp),
      targetMapLinear_snd_leftInclusion]
    simp only [map_zero, smul_zero]

end Product

section Cover

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Normalized opposite root vectors descend along a central cover by `SL₂` times a
split torus that induces an isogeny on maximal tori. -/
theorem exists_normalizedRootVectors_of_cover
    {G : GroupScheme (Spec Base)} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec Base)} {i : T.toGrp ⟶ G}
    (centralTorus : CommGroupScheme (Spec Base)) (hC : IsSplitTorus centralTorus.toGrp)
    (hT : IsSplitTorus T.toGrp)
    (q : SL ⊗ centralTorus.toGrp ⟶ G) (hq : IsCentralIsogeny q)
    (t : CommGroupScheme.prod D centralTorus ⟶ T)
    (htiso : IsIsogeny (CommGroupScheme.groupHom t))
    (hsq : (d ⊗ₘ 𝟙 centralTorus.toGrp) ≫ q = CommGroupScheme.groupHom t ≫ i)
    {root : characterLattice T} (hroot : root ∈ roots i) :
    ∃ e ∈ weightSpace i root, ∃ f ∈ weightSpace i (-root),
      e ≠ (0 : Additive (lieKernel G k)) ∧ ⁅⁅e, f⁆, e⁆ = (2 : k) • e := by
  have := hC.isAffineHom
  have := hq.isAffineHom_source
  have := hq.locallyOfFiniteType_source
  have : Flat (CommGroupScheme.groupHom t).hom.hom.left := htiso.2.1
  have : Surjective (CommGroupScheme.groupHom t).hom.hom.left := htiso.2.2
  have : Epi (CommGroupScheme.groupHom t).hom.hom.left := Flat.epi_of_flat_of_surjective _
  have hinj : Function.Injective (fun χ : characterLattice T => t ≫ χ) :=
    RealTorusSpace.characterRestrict_injective_of_epi t
  let S := CommGroupScheme.prod D centralTorus
  let j : S.toGrp ⟶ SL ⊗ centralTorus.toGrp := d ⊗ₘ 𝟙 centralTorus.toGrp
  have hS : IsSplitTorus S.toGrp := (isSplitTorus_splitTorus _).tensor hC
  have hsq' : j ≫ q = CommGroupScheme.groupHom t ≫ i := hsq
  have hroot'' : t ≫ root ∈ roots j :=
    (roots_bijOn_of_comp_eq hS hT t j i q hsq' hinj
      (roots_comp_eq_of_centralIsogeny (T := S) q hq j hS)).mapsTo hroot
  have hpull : t ≫ root ≠ 0 := hroot''.1
  obtain ⟨α, hα, hαroot⟩ := exists_root_of_mem_roots_sl2_tensor centralTorus hC hroot''
  obtain ⟨e, he, f, hf, he0, hbracket⟩ := SpecialLinear.FinSucc.exists_normalizedRootVectors hα
  let incl := leftInclusion SL centralTorus
  let e' := targetMapLinear incl k e
  let f' := targetMapLinear incl k f
  have he' : e' ∈ weightSpace j (t ≫ root) := by
    rw [← hαroot]
    exact mem_weightSpace_leftInclusion centralTorus d he
  have hf' : f' ∈ weightSpace j (t ≫ (-root)) := by
    rw [Preadditive.comp_neg, ← hαroot, ← Preadditive.comp_neg]
    exact mem_weightSpace_leftInclusion centralTorus d hf
  have hcomp (χ : characterLattice T) : weightSpace (j ≫ q) (t ≫ χ) = weightSpace i χ := by
    rw [hsq', weightSpace_comp_eq_of_character_injective hS hT t i hinj]
  have heG : targetMapLinear q k e' ∈ weightSpace i root := by
    rw [← hcomp root]
    exact lieKernelHomLinear_mem_weightSpace q j _ he'
  have hfG : targetMapLinear q k f' ∈ weightSpace i (-root) := by
    rw [← hcomp (-root)]
    exact lieKernelHomLinear_mem_weightSpace q j _ hf'
  refine ⟨targetMapLinear q k e', heG, targetMapLinear q k f', hfG, ?_, ?_⟩
  · intro hz
    have he'z : e' = 0 := (Submodule.disjoint_def.mp (weightSpace_disjoint hS j hpull)) _
      he' (mem_weightSpace_zero_of_central_kernel q hq.isCentral_kernelι j hz)
    apply he0
    rw [← targetMapLinear_fst_leftInclusion centralTorus e]
    change targetMapLinear (fst SL centralTorus.toGrp) k e' = 0
    rw [he'z, map_zero]
  · let φ := (targetMapLieHom q k).comp (targetMapLieHom incl k)
    change ⁅⁅φ e, φ f⁆, φ e⁆ = (2 : k) • φ e
    simpa only [LieHom.map_lie, map_smul] using congrArg φ hbracket

end Cover

end RankOneCentralCover

namespace Lie

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Every root of a split maximal torus has opposite root vectors with the normalized
double bracket. Isolate the root in a rank-one cocharacter centralizer and descend
the corresponding vectors from its central cover. -/
theorem exists_normalizedRootVectors (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    {root : characterLattice T} (hroot : root ∈ roots i) :
    ∃ e ∈ weightSpace i root, ∃ f ∈ weightSpace i (-root),
      e ≠ (0 : Additive (lieKernel G k)) ∧ ⁅⁅e, f⁆, e⁆ = (2 : k) • e := by
  have := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨ζ, hzero, hgeneric⟩ := RootReducedness.exists_cocharacter_pairing_eq_zero
    hT hroot.1 (hT.finite_relativeRoots i)
  let m := Dynamic.Affine.centralizerHom (CommGroupScheme.groupHom ζ ≫ i)
  have hm := Dynamic.Affine.isRepresentedBy_centralizerHom (CommGroupScheme.groupHom ζ ≫ i)
  have hmc := Dynamic.Affine.isClosedSubgroup_centralizerHom (CommGroupScheme.groupHom ζ ≫ i)
  have hM := dynamicCentralizerReductive k G hG _ _ m hmc hm
  have := hM.isAffineHom
  have := hM.smooth
  have : Mono m.hom.hom := hm.1
  let j := Dynamic.torusFactor i (CommGroupScheme.groupHom ζ) hm
  have hj : j ≫ m = i := Dynamic.torusFactor_comp i _ hm
  have hjmax : IsMaximalTorus j := IsMaximalTorus.of_comp hmc (by rwa [hj])
  have hr : root ∈ roots j := RootReducedness.mem_roots_torusFactor i ζ hm hroot hzero
  have hdep : ∀ a ∈ roots j, ∀ b ∈ roots j, ¬ LinearIndependent ℤ ![a, b] := by
    intro a ha b hb
    obtain ⟨haG, haζ⟩ := RootReducedness.mem_roots_of_mem_roots_torusFactor i ζ hm ha
    obtain ⟨hbG, hbζ⟩ := RootReducedness.mem_roots_of_mem_roots_torusFactor i ζ hm hb
    exact RootReducedness.not_linearIndependent_of_not_linearIndependent hT hroot.1 hbG.1
      (hgeneric a haG haζ) (hgeneric b hbG hbζ)
  obtain ⟨centralTorus, hC, q, t, hq, ht, hsq⟩ := rankOneCentralCover k _ hM T hT j hjmax ⟨root, hr⟩ hdep
  obtain ⟨e, he, f, hf, he0, hbracket⟩ :=
    RankOneCentralCover.exists_normalizedRootVectors_of_cover centralTorus hC hT q hq t ht hsq hr
  have heG := lieKernelHomLinear_mem_weightSpace m j _ he
  have hfG := lieKernelHomLinear_mem_weightSpace m j _ hf
  rw [hj] at heG hfG
  refine ⟨targetMapLinear m k e, heG, targetMapLinear m k f, hfG, ?_, ?_⟩
  · intro hz
    apply he0
    apply targetMapLinear_injective m k
    simpa only [map_zero] using hz
  · let φ := targetMapLieHom m k
    change ⁅⁅φ e, φ f⁆, φ e⁆ = (2 : k) • φ e
    simpa only [LieHom.map_lie, map_smul] using congrArg φ hbracket

end Lie

end Langlands.GroupScheme
