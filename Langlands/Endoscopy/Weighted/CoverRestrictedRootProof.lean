import Langlands.Endoscopy.Weighted.CoverRoots
import Langlands.Endoscopy.Weighted.FaceCoverProof
import Langlands.GroupScheme.CentralIsogeny.NonzeroWeightEquivalence
import Langlands.GroupScheme.Derived.TorusTangent
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Torus.RelativeCocharacterCentralizers
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.Dynamic.RepresentedStructure

/-!
# The restricted roots of the simply connected cover of a Levi subgroup

This module proves `CoverRestrictedRootStatement` (Waldspurger §4.4, pp. 144–146): for a
nonzero character `ψ` of the split central torus `A_{R_sc}` of `R_sc`, the preimage of `R` in the
simply connected cover, `ψ` is the restriction through `τ` of a relative root of `A₀` in `D` that
pairs to zero with the face cocharacter `ν_Q` if and only if `ψ` is the restriction through
`Vs.f : A_{R_sc} ⟶ A₀s` of a relative root of the split torus `A₀s` of `L_sc`.

## Proof

Write `t : A_{R_sc} ⟶ L_sc` for `Vs.f` followed by `i₀s : A₀s ⟶ L_sc`, and `c : A₀ ⟶ L_Q` for
the factorization of `i₀` through the centralizer `L_Q` of the face cocharacter
(`Dynamic.torusFactor`). The compatibilities of the cover data show `t ≫ πL = (τ ≫ V.f) ≫ c`.

* By `mem_roots_comp_iff` and `Dynamic.mem_roots_torusFactor_iff` (the roots of the centralizer
  of a cocharacter are the roots pairing to zero with it), the left side says that `ψ` is a root
  of `A_{R_sc}` acting on `Lie(L_Q)` through `t ≫ πL`; by `mem_roots_comp_iff`, the right side
  says that `ψ` is a root of `A_{R_sc}` acting on `Lie(L_sc)` through `t`.
* A nonzero `ψ`-weight vector of `Lie(L_Q)` maps into `Lie(D)`, where it lies in the image of
  `Lie(D_der)` (`ψ ≠ 0`), lifts to a `ψ`-weight vector of `Lie(D_der)` and then of `Lie(D_sc)`
  (the central isogeny `D_sc ⟶ D_der` is bijective on nonzero weight spaces). As `L_sc` is the
  preimage of `L_Q` in `D_sc`, this lift lies in `Lie(L_sc)`; its image in `Lie(L_Q)` is the
  original vector since `Lie(L_Q) ⟶ Lie(D)` is injective.
* Conversely, a `ψ`-weight vector of `Lie(L_sc)` killed by `πL` is killed by
  `Lie(D_sc) ⟶ Lie(D)`, hence by `Lie(D_sc) ⟶ Lie(D_der)`, which is injective on nonzero weight
  spaces because its kernel is central; so it is zero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u v w w'

namespace Langlands.GroupScheme

/-- A tangent vector of `G` whose point over the dual numbers lies in a subgroup functor `F`
represented by `j : H ⟶ G` is the image of a tangent vector of `H`. -/
theorem mem_range_targetMapLinear_of_isRepresentedBy {R : CommRingCat.{u}}
    {G H : GroupScheme (Spec R)} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {F : SubgroupFunctor G} {j : H ⟶ G} (hj : F.IsRepresentedBy j)
    (X : Additive (lieKernel G R))
    (hX : X.toMul.val ∈ F.carrier ((algSpec R).obj (op (CommAlgCat.of R (DualNumber R))))) :
    X ∈ LinearMap.range (Lie.targetMapLinear j R) := by
  have : Mono j.hom.hom := hj.1
  rw [← hj.2] at hX
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.1 hX
  have hyk : y ∈ lieKernel H R := mem_lieKernel_of_comp j y (by rw [hy]; exact X.toMul.property)
  refine ⟨Additive.ofMul ⟨y, hyk⟩, ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  exact hy

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E}

/-- The inclusion `L_Q ⟶ D` of the Levi subgroup of a face is a closed subgroup. -/
theorem FaceLevi.isClosedSubgroup_incl [FiniteDimensional ℝ E] (FLv : FaceLevi Rr V Q) :
    IsClosedSubgroup FLv.incl :=
  Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ FLv.represents

/-- **The restricted roots of the cover** (Waldspurger §4.4, pp. 144–146). -/
theorem coverRestrictedRoot : CoverRestrictedRootStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ X B U m T H _ _ i j P C L E _ _ _ A₀ i₀ R Rr V Q FLv CL CA ψ hψ
  -- The structure of `D`, its derived group and the simply connected cover.
  have hcov := CL.isCover
  have hss := hcov.isSimplyConnectedCover
  have hder := hss.isSemisimple.isConnectedReductive
  have hcr := hss.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth P.D.X.hom := hcov.isConnectedReductive.smooth
  have : IsAffineHom CL.derived.X.hom := hder.isAffineHom
  have : Smooth CL.derived.X.hom := hder.smooth
  have : IsAffineHom CL.cover.X.hom := hcr.isAffineHom
  have : Smooth CL.cover.X.hom := hcr.smooth
  have : LocallyOfFiniteType P.D.X.hom := inferInstance
  -- Instance search does not see through the abbreviation `P.D = identityComponent _` to the
  -- group and module structures of its Lie kernel.
  let : CommGroup (lieKernel P.D F) := lieKernelCommGroup P.D
  let : Module F (Additive (lieKernel P.D F)) := lieKernelModule P.D
  have : LocallyOfFiniteType CL.derived.X.hom := inferInstance
  have : LocallyOfFiniteType CL.cover.X.hom := inferInstance
  have : Mono CL.d.hom.hom := hcov.isDerivedSubgroup.isRepresentedBy.1
  have : Mono CL.incl.hom.hom := CL.preimage.1
  have : Mono FLv.incl.hom.hom := FLv.represents.1
  have : LocallyOfFiniteType FLv.group.X.hom := FLv.isClosedSubgroup_incl.locallyOfFiniteType
  -- `L_sc` is the fibre product of `L_Q ⟶ D` and `D_sc ⟶ D`, hence closed in `D_sc`.
  have : LocallyOfFiniteType CL.levi.X.hom := by
    have hp := IsPullback.map (Over.forget _)
      (isPullback_pullback_hom FLv.incl (CL.π ≫ CL.d))
    have hsnd : IsClosedSubgroup (pullback.snd FLv.incl (CL.π ≫ CL.d)) :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) hp FLv.isClosedSubgroup_incl
    have hrepFL : (SubgroupFunctor.range FLv.incl).IsRepresentedBy FLv.incl :=
      ⟨inferInstance, rfl⟩
    exact (CL.preimage.isClosedSubgroup (hrepFL.comap_pullback_snd (CL.π ≫ CL.d))
      hsnd).locallyOfFiniteType
  -- The torus `A_{R_sc}` acting on `L_sc`, and `A₀` acting on `L_Q`.
  obtain ⟨t, ht⟩ : ∃ t, t = CommGroupScheme.groupHom CA.Vs.f ≫ CA.i₀s := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Dynamic.torusFactor i₀
      (CommGroupScheme.groupHom (FLv.ν ≫ V.f)) FLv.represents := ⟨_, rfl⟩
  have hcomp : c ≫ FLv.incl = i₀ := by rw [hc]; exact Dynamic.torusFactor_comp _ _ _
  -- The action of `A_{R_sc}` on `L_Q` through `L_sc` is its action through `τ` and `A₀`.
  have hkey : t ≫ CL.πL = CommGroupScheme.groupHom (CA.τ ≫ V.f) ≫ c := by
    apply FLv.represents.hom_ext
    calc (t ≫ CL.πL) ≫ FLv.incl
        = (CommGroupScheme.groupHom CA.Vs.f ≫ CA.i₀s) ≫ CL.πL ≫ FLv.incl := by
          rw [ht, Category.assoc]
      _ = (CA.Vs.fM ≫ CL.rIncl) ≫ CL.πL ≫ FLv.incl := by rw [CA.Vs.inLevi]
      _ = CA.Vs.fM ≫ (CL.rIncl ≫ CL.πL) ≫ FLv.incl := by simp only [Category.assoc]
      _ = CA.Vs.fM ≫ (CL.πR ≫ FLv.rL) ≫ FLv.incl := by rw [CL.commR]
      _ = (CA.Vs.fM ≫ CL.πR) ≫ FLv.rL ≫ FLv.incl := by simp only [Category.assoc]
      _ = (CommGroupScheme.groupHom CA.τ ≫ V.fM) ≫ (L.l ≫ L.p) := by
          rw [CA.compat, FLv.inLevi]
      _ = CommGroupScheme.groupHom CA.τ ≫ (V.fM ≫ (L.l ≫ L.p)) := Category.assoc _ _ _
      _ = CommGroupScheme.groupHom CA.τ ≫ CommGroupScheme.groupHom V.f ≫ i₀ := by
          rw [V.inLevi]
      _ = (CommGroupScheme.groupHom (CA.τ ≫ V.f) ≫ c) ≫ FLv.incl := by
          rw [Category.assoc, hcomp]
          rfl
  -- The action of `A_{R_sc}` on `D` through `L_Q` is its action through `D_sc` and `D_der`.
  have hD : (t ≫ CL.πL) ≫ FLv.incl = ((t ≫ CL.incl) ≫ CL.π) ≫ CL.d := by
    simp only [Category.assoc]
    rw [← CL.comm]
  -- The left side: `ψ` is a root of `A_{R_sc}` on `L_Q`.
  have hL : (∃ χ ∈ relativeRoots i₀, latticePairing A₀ χ (FLv.ν ≫ V.f) = 0 ∧
      CA.τ ≫ V.f ≫ χ = ψ) ↔ ψ ∈ roots (t ≫ CL.πL) := by
    rw [hkey, mem_roots_comp_iff Rr.split CA.Vs.split (CA.τ ≫ V.f) c ψ]
    constructor
    · rintro ⟨χ, hχ, h0, hψχ⟩
      refine ⟨hψ, χ, ?_, by rw [Category.assoc]; exact hψχ⟩
      rw [hc]
      exact (Dynamic.mem_roots_torusFactor_iff i₀ (FLv.ν ≫ V.f) FLv.represents χ).2 ⟨hχ, h0⟩
    · rintro ⟨-, χ, hχ, hψχ⟩
      rw [hc] at hχ
      obtain ⟨hχ, h0⟩ :=
        (Dynamic.mem_roots_torusFactor_iff i₀ (FLv.ν ≫ V.f) FLv.represents χ).1 hχ
      exact ⟨χ, hχ, h0, by rw [← Category.assoc]; exact hψχ⟩
  -- The right side: `ψ` is a root of `A_{R_sc}` on `L_sc`.
  have hR : (∃ χs ∈ relativeRoots CA.i₀s, CA.Vs.f ≫ χs = ψ) ↔ ψ ∈ roots t := by
    rw [ht, mem_roots_comp_iff CA.Rrs.split CA.Vs.split CA.Vs.f CA.i₀s ψ]
    exact ⟨fun h => ⟨hψ, h⟩, fun h => h.2⟩
  rw [hL, hR]
  constructor
  · -- A nonzero `ψ`-weight vector of `Lie(L_Q)` lies in the image of `Lie(D_der)`, lifts to
    -- `Lie(D_sc)`, and the lift lies in `Lie(L_sc)`.
    rintro ⟨-, hne⟩
    obtain ⟨Xv, hXv, hXv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hX' : Lie.targetMapLinear FLv.incl F Xv ∈
        weightSpace (((t ≫ CL.incl) ≫ CL.π) ≫ CL.d) ψ := by
      rw [← hD]
      exact lieKernelHomLinear_mem_weightSpace FLv.incl (t ≫ CL.πL) ψ hXv
    obtain ⟨X'', hX'', hX''d⟩ := Lie.exists_weightSpace_preimage CL.d ((t ≫ CL.incl) ≫ CL.π)
      CA.Vs.split hX'
      (hcov.isDerivedSubgroup.weightSpace_le_range_targetMapLinear _ CA.Vs.split hψ hX')
    obtain ⟨W, hW⟩ := Lie.weightSpaceMap_surjective_of_centralIsogeny CL.π
      hss.isCentralIsogeny (t ≫ CL.incl) CA.Vs.split hψ ⟨X'', hX''⟩
    have hWπ : Lie.targetMapLinear CL.π F (W : Additive (lieKernel CL.cover F)) = X'' :=
      congrArg Subtype.val hW
    have hWd : Lie.targetMapLinear CL.d F (Lie.targetMapLinear CL.π F
        (W : Additive (lieKernel CL.cover F))) = Lie.targetMapLinear FLv.incl F Xv := by
      rw [hWπ, hX''d]
    have hWr : (W : Additive (lieKernel CL.cover F)) ∈
        LinearMap.range (Lie.targetMapLinear CL.incl F) := by
      apply mem_range_targetMapLinear_of_isRepresentedBy CL.preimage
      rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
      refine ⟨Xv.toMul.val, ?_⟩
      have h1 := congrArg (fun Z : Additive (lieKernel P.D F) => Z.toMul.val) hWd
      change ((W : Additive (lieKernel CL.cover F)).toMul.val ≫ CL.π.hom.hom) ≫
        CL.d.hom.hom = Xv.toMul.val ≫ FLv.incl.hom.hom at h1
      rw [Grp.comp_hom_hom, ← Category.assoc, h1]
    obtain ⟨Y, hY, hYW⟩ := Lie.exists_weightSpace_preimage CL.incl t CA.Vs.split W.property hWr
    refine ⟨hψ, fun hbot => hXv0 ?_⟩
    have hY0 : Y = 0 := by
      rw [hbot] at hY
      exact (Submodule.mem_bot F).1 hY
    apply Lie.targetMapLinear_injective FLv.incl F
    rw [← hWd, ← hYW, hY0, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero,
      LinearMap.map_zero]
  · -- A nonzero `ψ`-weight vector of `Lie(L_sc)` has a nonzero image in `Lie(L_Q)`, because
    -- its image in `Lie(D)` is nonzero.
    rintro ⟨-, hne⟩
    obtain ⟨Y, hY, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨hψ, fun hbot => hY0 ?_⟩
    have hZ := lieKernelHomLinear_mem_weightSpace CL.πL t ψ hY
    rw [hbot] at hZ
    have hZ0 := (Submodule.mem_bot F).1 hZ
    have h1 : Lie.targetMapLinear CL.d F (Lie.targetMapLinear CL.π F
        (Lie.targetMapLinear CL.incl F Y)) = 0 := by
      have h := congrArg (fun f => Lie.targetMapLinear f F Y) CL.comm
      simp only [Lie.targetMapLinear_comp, LinearMap.comp_apply] at h
      rw [h, hZ0, LinearMap.map_zero]
    have h2 : Lie.targetMapLinear CL.π F (Lie.targetMapLinear CL.incl F Y) = 0 :=
      Lie.targetMapLinear_injective CL.d F (by rw [h1, LinearMap.map_zero])
    have hIY := lieKernelHomLinear_mem_weightSpace CL.incl t ψ hY
    have h3 : (⟨_, hIY⟩ : weightSpace (t ≫ CL.incl) ψ) = 0 :=
      Lie.weightSpaceMap_injective_of_central_kernel CL.π
        hss.isCentralIsogeny.isCentral_kernelι (t ≫ CL.incl) CA.Vs.split hψ
        (by rw [LinearMap.map_zero]; exact Subtype.ext h2)
    apply Lie.targetMapLinear_injective CL.incl F
    rw [LinearMap.map_zero]
    exact congrArg Subtype.val h3

end Langlands.Endoscopy.Weighted
