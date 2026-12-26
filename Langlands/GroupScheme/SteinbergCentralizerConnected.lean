import Langlands.GroupScheme.Reductive.RootwiseWeylReductivity
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Reductive.RootDatumWeylProof
import Langlands.GroupScheme.Reductive.RootDatumWeylLift
import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.GroupScheme.Torus.TransporterFunctoriality
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.SolvableFixedAlgClosedCore
import Langlands.GroupScheme.Torus.KernelDiagonalizable
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.PointCentralizer
import Langlands.LinearAlgebra.ReflectionStabilizerLattice

/-! # Steinberg's connectedness theorem over an algebraically closed field

Let `G` be a connected reductive group over an algebraically closed field `K`, with a split
maximal torus `i : T ⟶ G` and a reduced root datum `P` of `i` whose coroots span a saturated
sublattice of the cocharacter lattice. For a rational point `t` of `T`, every smooth affine
closed subgroup `C` representing the centralizer of `i(t)` is connected. This is Steinberg's
theorem that centralizers of semisimple elements are connected when the derived group is simply
connected.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

namespace SteinbergCentralizer

variable {K : Type u} [Field K]

/-- The automorphism of the underlying group scheme of `T` given by an automorphism of `T`. -/
def toGrpIso {S : Scheme.{u}} {T : CommGroupScheme S} (σ : T ≅ T) : T.toGrp ≅ T.toGrp where
  hom := CommGroupScheme.groupHom σ.hom
  inv := CommGroupScheme.groupHom σ.inv
  hom_inv_id := congrArg CommGroupScheme.groupHom σ.hom_inv_id
  inv_hom_id := congrArg CommGroupScheme.groupHom σ.inv_hom_id

/-- Evaluation of characters at a rational point of `T`, with values in `Kˣ`. -/
def pointValue {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X) :
    Multiplicative (characterLattice T) →* Kˣ :=
  (Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom).comp
    (characterLattice.pointCharacters T _ t)

theorem pointCharacters_eq_one_of_pointValue_eq_one
    {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X) {χ : Multiplicative (characterLattice T)}
    (h : pointValue t χ = 1) : characterLattice.pointCharacters T _ t χ = 1 := by
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom).1
  apply Units.ext
  apply hinj
  have h' := congrArg (fun u : Kˣ => (u : K)) h
  simpa [pointValue] using h'

/-- **The Weyl step.** An automorphism of `T` realized by a point normalizing `i` and fixing
the rational point `t` acts on characters by an element of every subgroup containing the
reflections in the roots trivial at `t`, when the coroots span a saturated sublattice. -/
theorem characterAut_mem_of_fixes
    {G : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (hT : IsSplitTorus T.toGrp)
    {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i) {J : Type u} [Finite J]
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)} [P.IsReduced]
    [Module.IsTorsionFree ℤ (cocharacterLattice T ⧸ P.corootSpan ℤ)]
    (hP : haveI := hG.isAffineHom; IsRootDatumOf i P)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X)
    (W : Subgroup (characterLattice T ≃ₗ[ℤ] characterLattice T))
    (hW : ∀ j, characterLattice.pointCharacters T _ t (.ofAdd (P.root j)) = 1 →
      P.reflection j ∈ W)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X} {σ : T ≅ T}
    (hn : IsNormalizingPoint i n σ)
    (hfix : t ≫ (CommGroupScheme.groupHom σ.hom).hom.hom = t) :
    characterAut σ ∈ W := by
  have := hG.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Module.Free ℤ (characterLattice T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  have : Module.Finite ℤ (characterLattice T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).2
  have : Module.Finite ℤ (cocharacterLattice T) := hT.finite_cocharacterLattice
  have : Module.IsTorsionFree ℤ (cocharacterLattice T) := hT.torsionFree_cocharacterLattice
  have : Module.Free ℤ (cocharacterLattice T) := Module.free_of_finite_type_torsion_free'
  let nN : normalizerPoints i := ⟨n, σ, hn⟩
  have hmem : characterAut σ ∈ weylImage i :=
    ⟨nN, LinearEquiv.ext fun χ => weylAction_eq i (n := nN) hn χ⟩
  rw [(weylGroup K G hG T hT i hi J P hP).1] at hmem
  have he : characterAut σ ∈ Subgroup.closure (Set.range P.reflection) := by
    rw [← RootPairing.range_weylGroup_weightHom]
    obtain ⟨w, hw, hwe⟩ := Subgroup.mem_map.mp hmem
    exact ⟨⟨w, hw⟩, hwe⟩
  have hinv : t ≫ (CommGroupScheme.groupHom σ.inv).hom.hom = t := by
    conv_lhs => rw [← hfix]
    rw [← comp_groupHom_comp, Iso.hom_inv_id]
    rfl
  refine LinearAlgebra.ReflectionStabilizer.mem_of_fixes P (pointValue t) W
    (fun j hj => hW j (pointCharacters_eq_one_of_pointValue_eq_one t hj)) he fun χ => ?_
  change (Units.map _) (characterLattice.pointCharacters T _ t (.ofAdd (σ.inv ≫ χ))) =
    (Units.map _) (characterLattice.pointCharacters T _ t (.ofAdd χ))
  rw [characterLattice.pointCharacters_apply, characterLattice.pointCharacters_apply,
    comp_groupHom_comp, hinv]

/-- **Reflections in roots trivial at `t` come from the identity component.** Let `α` be a root
of `i` with `α(t) = 1`. The centralizer `M` of a cocharacter orthogonal to `α` and generic
otherwise is connected reductive with roots `±α`, so `i(t)` is central in `M`. Hence `M` lies
in the identity component of the centralizer `C` of `i(t)`, and the Weyl inversion of `α`
inside `M` gives a point of the identity component of `C` acting on characters by the
reflection in `α`. -/
theorem exists_reflection_point [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (hT : IsSplitTorus T.toGrp)
    {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i) {J : Type u}
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)} [P.IsReduced]
    (hP : haveI := hG.isAffineHom; IsRootDatumOf i P)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X)
    {C : GroupScheme (Spec (CommRingCat.of K))} {jC : C ⟶ G}
    (hrep : (G.pointCentralizer (t ≫ i.hom.hom)).IsRepresentedBy jC)
    [Smooth C.X.hom] [IsAffineHom C.X.hom] (idx : J)
    (hidx : characterLattice.pointCharacters T _ t (.ofAdd (P.root idx)) = 1) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X) (σ : T ≅ T),
      n ∈ (SubgroupFunctor.range (identityComponentι C ≫ jC)).carrier _ ∧
        IsNormalizingPoint i n σ ∧ characterAut σ = P.reflection idx := by
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨n, σ, hn, hσ⟩ := hP.2.2 idx
  have hα : P.root idx ∈ roots i := by
    rw [← hP.2.1]
    exact ⟨idx, rfl⟩
  have h1 : σ.inv ≫ P.root idx = -P.root idx := by
    have h := congrArg (fun e => e (P.root idx)) hσ
    simpa only [characterAut_apply, RootPairing.reflection_apply_self] using h
  have h2 : P.root idx = -(σ.hom ≫ P.root idx) := by
    have h := congrArg (fun χ => σ.hom ≫ χ) h1
    simpa only [Iso.hom_inv_id_assoc, Preadditive.comp_neg] using h
  have hσα : σ.hom ≫ P.root idx = -P.root idx := (neg_eq_iff_eq_neg.mpr h2).symm
  have hw : RootwiseWeyl.IsWeylInversion i (P.root idx) (toGrpIso σ)
      ((Lie.affineSelfTestIso _).hom ≫ n) := by
    refine ⟨?_, ?_, ?_⟩
    · change CommGroupScheme.groupHom (σ.hom ≫ P.root idx) =
        CommGroupScheme.groupHom (-P.root idx)
      rw [hσα]
    · intro ν hν
      change CommGroupScheme.groupHom (ν ≫ σ.hom) = CommGroupScheme.groupHom ν
      have h0 : P.root' idx ν = 0 := by
        change P.toLinearMap (P.root idx) ν = 0
        rw [hP.1]
        exact hν
      rw [comp_hom_eq_coreflection_of_characterAut hP.1 hσ ν, RootPairing.coreflection_apply,
        h0, zero_smul, sub_zero]
    · exact hn.isTransporter.restrict _
  have hself : torusCentralizer i = SubgroupFunctor.range i := maximalTorusCentralizer K G hG T i hi
  have hdim : ∀ β ∈ roots i, Module.finrank K (weightSpace i β) = 1 := by
    intro β hβ
    rw [← hP.2.1] at hβ
    obtain ⟨j, rfl⟩ := hβ
    exact SplitKillingForm.finrank_weightSpace_root hG hT i hi P hP j
  have hred : ∀ α ∈ roots i, ∀ β ∈ roots i,
      (∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) → β = α ∨ β = -α := by
    rintro α hα β hβ ⟨a, b, ha, hab⟩
    rw [← hP.2.1] at hα hβ
    obtain ⟨k, rfl⟩ := hα
    obtain ⟨l, rfl⟩ := hβ
    refine RootPairing.IsReduced.eq_or_eq_neg (P := P) l k fun hli => ha ?_
    exact (LinearIndependent.pair_iff.mp hli a (-b) (by rw [neg_smul, hab, add_neg_cancel])).1
  obtain ⟨ζ, hζα, hζ⟩ := RootwiseWeyl.exists_orthogonalCocharacter hT i hα.1
  let χ := CommGroupScheme.groupHom ζ ≫ i
  let M := Dynamic.Affine.centralizerScheme χ
  let m : M ⟶ G := Dynamic.Affine.centralizerHom χ
  have hm : (Dynamic.centralizer χ).IsRepresentedBy m :=
    Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hmc : IsClosedSubgroup m := Dynamic.Affine.isClosedSubgroup_centralizerHom χ
  have hM : IsConnectedReductive M :=
    RootwiseWeyl.isConnectedReductive_centralizer i hT hi.2.1 hself hdim hred hα hw hζα hζ hm hmc
  have := hM.isAffineHom
  have := hM.connectedSpace
  have : Mono m.hom.hom := hm.1
  let tM : T.toGrp ⟶ M := hm.liftOfLE i (range_le_centralizer_groupHom_comp i ζ)
  have ht : tM ≫ m = i := hm.liftOfLE_comp i _
  have hmax : IsMaximalTorus tM := IsMaximalTorus.of_comp hmc (by rw [ht]; exact hi)
  have hroots : ∀ β ∈ roots tM, β = P.root idx ∨ β = -P.root idx := by
    intro β hβ
    have hβi : β ∈ roots i := by
      have h := roots_subset_comp m tM hβ
      rwa [ht] at h
    exact hred _ hα β hβi
      (hζ β hβi (RootwiseWeyl.pairing_eq_zero_of_mem_roots i ζ hm tM ht hβ))
  have hcent : t ≫ tM.hom.hom ∈ (center M).carrier (Over.mk (𝟙 _)) := by
    refine (splitRootKernelCenter K M T tM hM hT hmax _ _).mpr ⟨t, rfl, fun β hβ => ?_⟩
    rcases hroots β hβ with rfl | rfl
    · exact hidx
    · rw [ofAdd_neg, map_inv, hidx, inv_one]
  have hle : SubgroupFunctor.range m ≤ G.pointCentralizer (t ≫ i.hom.hom) := by
    intro U p hp
    obtain ⟨q, rfl⟩ := SubgroupFunctor.mem_range.mp hp
    rw [mem_pointCentralizer]
    have hx : toUnit U ≫ t ≫ i.hom.hom = (toUnit U ≫ t ≫ tM.hom.hom) ≫ m.hom.hom := by
      rw [← ht]
      simp only [Grp.comp_hom_hom, Category.assoc]
    have hc : Commute (toUnit U ≫ t ≫ tM.hom.hom) q := hcent U (toUnit U) q
    rw [hx, ← MonObj.mul_comp, ← MonObj.mul_comp, hc.eq]
  let φM : M ⟶ C := hrep.liftOfLE m hle
  have hφM : φM ≫ jC = m := hrep.liftOfLE_comp m hle
  let ψ : M ⟶ identityComponent C := IdentityComponent.factor C φM
  have hψ : ψ ≫ identityComponentι C = φM := IdentityComponent.factor_identityComponentι C φM
  obtain ⟨n', hn'⟩ := hw.exists_lift i hζα hm tM ht
  have htr := hn'.map m
  rw [Category.assoc, ht] at htr
  have hnorm := RankOneWeylCriterion.comp_innerIso_hom_of_isTransporter _ _ _ htr
  refine ⟨(Lie.affineSelfTestIso _).inv ≫ n' ≫ m.hom.hom, σ, ?_, hnorm, hσ⟩
  refine SubgroupFunctor.mem_range.mpr ⟨(Lie.affineSelfTestIso _).inv ≫ n' ≫ ψ.hom.hom, ?_⟩
  rw [← hφM, ← hψ]
  simp only [Grp.comp_hom_hom, Category.assoc]

/-- **Steinberg's connectedness theorem over an algebraically closed field.** Let `i` be a split
maximal torus of a connected reductive group `G` with a reduced root datum `P` whose coroots
span a saturated sublattice of the cocharacter lattice. For a rational point `t` of `T`, every
smooth affine closed subgroup `C` representing the centralizer of `i(t)` is connected. -/
theorem connectedSpace_of_isRepresentedBy [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (hT : IsSplitTorus T.toGrp)
    {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i) {J : Type u} [Finite J]
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)} [P.IsReduced]
    [Module.IsTorsionFree ℤ (cocharacterLattice T ⧸ P.corootSpan ℤ)]
    (hP : haveI := hG.isAffineHom; IsRootDatumOf i P)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X)
    {C : GroupScheme (Spec (CommRingCat.of K))} {jC : C ⟶ G}
    (hrep : (G.pointCentralizer (t ≫ i.hom.hom)).IsRepresentedBy jC)
    (hclosed : IsClosedSubgroup jC) [Smooth C.X.hom] [IsAffineHom C.X.hom] :
    ConnectedSpace C.X.left := by
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have : Mono jC.hom.hom := hrep.1
  let x := t ≫ i.hom.hom
  let f : identityComponent C ⟶ G := identityComponentι C ≫ jC
  have hfc : IsClosedSubgroup f :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hclosed
  let R0 := (SubgroupFunctor.range f).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K))))
  let W0 := (R0.subgroupOf (normalizerPoints i)).map (weylAction i)
  have hW0 : ∀ {n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X} {σ : T ≅ T},
      n ∈ R0 → IsNormalizingPoint i n σ → characterAut σ ∈ W0 := by
    intro n σ hn hσ
    let nN : normalizerPoints i := ⟨n, σ, hσ⟩
    exact Subgroup.mem_map.mpr ⟨nN, Subgroup.mem_subgroupOf.mpr hn,
      LinearEquiv.ext fun χ => weylAction_eq i (n := nN) hσ χ⟩
  have hrefl : ∀ idx, characterLattice.pointCharacters T _ t (.ofAdd (P.root idx)) = 1 →
      P.reflection idx ∈ W0 := by
    intro idx h
    obtain ⟨n, σ, hn, hσ, he⟩ := exists_reflection_point hG hT hi hP t hrep idx h
    rw [← he]
    exact hW0 hn hσ
  -- points of `C` commute with `x`
  have hcomm : ∀ d : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ C.X,
      (d ≫ jC.hom.hom) * x = x * (d ≫ jC.hom.hom) := by
    intro d
    have h : d ≫ jC.hom.hom ∈ (G.pointCentralizer x).carrier _ := by
      rw [← hrep.2]
      exact SubgroupFunctor.mem_range.mpr ⟨d, rfl⟩
    rw [mem_pointCentralizer] at h
    have hu : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫ x = x := by
      rw [Subsingleton.elim (toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K))))) (𝟙 _)]
      exact Category.id_comp x
    rwa [hu] at h
  -- the torus lies in the identity component
  have hleT : SubgroupFunctor.range i ≤ G.pointCentralizer x := by
    intro U p hp
    obtain ⟨q, rfl⟩ := SubgroupFunctor.mem_range.mp hp
    rw [mem_pointCentralizer]
    have hx : toUnit U ≫ x = (toUnit U ≫ t) ≫ i.hom.hom := (Category.assoc _ _ _).symm
    rw [hx, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  have : ConnectedSpace T.toGrp.X.left := IsSplitTorus.connectedSpace hT
  let tC : T.toGrp ⟶ C := hrep.liftOfLE i hleT
  have htC : tC ≫ jC = i := hrep.liftOfLE_comp i hleT
  let t0 : T.toGrp ⟶ identityComponent C := IdentityComponent.factor C tC
  have ht0 : t0 ≫ f = i := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι, htC]
  have hmax0 : IsMaximalTorus t0 := IsMaximalTorus.of_comp hfc (by rw [ht0]; exact hi)
  have hiR0 : ∀ s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X, s ≫ i.hom.hom ∈ R0 := by
    intro s
    refine SubgroupFunctor.mem_range.mpr ⟨s ≫ t0.hom.hom, ?_⟩
    rw [← ht0]
    simp only [Grp.comp_hom_hom, Category.assoc]
  apply IdentityComponent.connectedSpace_of_forall_mem_range
  intro c
  let c' := c ≫ jC.hom.hom
  -- the conjugate torus
  let t0' : T.toGrp ⟶ identityComponent C := IdentityComponent.factor C (tC ≫ (C.innerIso c).hom)
  have ht0' : t0' ≫ f = i ≫ (G.innerIso c').hom := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι, Category.assoc,
      innerIso_hom_comp, ← Category.assoc, htC]
  have hmax0' : IsMaximalTorus t0' := by
    refine IsMaximalTorus.of_comp (hfc.comp_iso (G.innerIso c').symm) ?_
    rw [← Category.assoc, ht0', Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hi
  obtain ⟨g, φ, hg⟩ := maximalTorusConjugacy K (identityComponent C) T T t0' t0 hmax0' hmax0
  let g' := g ≫ f.hom.hom
  have hg'R0 : g' ∈ R0 := SubgroupFunctor.mem_range.mpr ⟨g, rfl⟩
  have hN : IsNormalizingPoint i (g' * c') φ := by
    have h := congrArg (· ≫ f) hg
    simp only [Category.assoc] at h
    rw [innerIso_hom_comp f g, ← Category.assoc t0', ht0', ht0] at h
    rw [IsNormalizingPoint, innerIso_mul_hom, ← h, Category.assoc]
  -- `φ` fixes `t`
  have hgc : (g' * c') * x = x * (g' * c') := by
    have h1 := hcomm (g ≫ (identityComponentι C).hom.hom)
    have h2 := hcomm c
    have hg'' : g' = (g ≫ (identityComponentι C).hom.hom) ≫ jC.hom.hom := by
      simp only [g', f, Grp.comp_hom_hom, Category.assoc]
    rw [hg'']
    rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hfixT : t ≫ (CommGroupScheme.groupHom φ.hom).hom.hom = t := by
    have htr := hN.isTransporter (Over.mk (𝟙 (Spec (CommRingCat.of K)))) (𝟙 _) t
    simp only [Category.id_comp] at htr
    have h3 : (t ≫ (CommGroupScheme.groupHom φ.hom ≫ i).hom.hom) * (g' * c') =
        x * (g' * c') := by
      rw [htr, hgc]
    have h4 := mul_right_cancel h3
    apply (cancel_mono i.hom.hom).mp
    simpa only [Grp.comp_hom_hom, Category.assoc] using h4
  have hA3 : characterAut φ ∈ W0 := characterAut_mem_of_fixes hG hT hi hP t W0 hrefl hN hfixT
  obtain ⟨⟨n0, hn0N⟩, hn0R, hn0e⟩ := Subgroup.mem_map.mp hA3
  rw [Subgroup.mem_subgroupOf] at hn0R
  let nN : normalizerPoints i := ⟨g' * c', φ, hN⟩
  have hnN : weylAction i nN = characterAut φ :=
    LinearEquiv.ext fun χ => weylAction_eq i (n := nN) hN χ
  have hker : (⟨n0, hn0N⟩ : normalizerPoints i)⁻¹ * nN ∈ (weylAction i).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hn0e, hnN, inv_mul_cancel]
  rw [(weylGroup K G hG T hT i hi J P hP).2, Subgroup.mem_subgroupOf] at hker
  have hcen : n0⁻¹ * (g' * c') ∈ centralizerPoints i := hker
  have htc : n0⁻¹ * (g' * c') ∈ (torusCentralizer i).carrier _ :=
    (mem_torusCentralizer_base_iff i _).mpr ((mem_centralizerPoints i).mp hcen)
  rw [maximalTorusCentralizer K G hG T i hi] at htc
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp htc
  have hsR0 : n0⁻¹ * (g' * c') ∈ R0 := hs ▸ hiR0 s
  have hc'R0 : c' ∈ R0 := by
    have hc'eq : c' = g'⁻¹ * (n0 * (n0⁻¹ * (g' * c'))) := by group
    rw [hc'eq]
    exact R0.mul_mem (R0.inv_mem hg'R0) (R0.mul_mem hn0R hsR0)
  obtain ⟨d, hd⟩ := SubgroupFunctor.mem_range.mp hc'R0
  refine SubgroupFunctor.mem_range.mpr ⟨d, ?_⟩
  apply (cancel_mono jC.hom.hom).mp
  simpa only [f, Grp.comp_hom_hom, Category.assoc] using hd

end SteinbergCentralizer

end Langlands.GroupScheme
