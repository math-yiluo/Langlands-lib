import Langlands.Stabilization.Singular.NeutralTangent
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Lie.FullLieOpenSubgroup
import Langlands.GroupScheme.Lie.AdRangeBaseChange
import Langlands.GroupScheme.Rational.TangentImageBaseChange
import Langlands.GroupScheme.Rational.RepresentedLieUniqueness
import Langlands.GroupScheme.SubgroupIntersection
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof

/-! # Equality of neutral subgroups from the tangent spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.RelativeRoot Endoscopy.Weighted
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

section Comparison

variable {k : Type u} [Field k] {G C H : GroupScheme (Spec (CommRingCat.of k))}
    {Z W : SubgroupFunctor G} {c : C ⟶ G} {j : H ⟶ G}

/-- A monomorphism represents the neutral group exactly when its range is the range of
an identity component inclusion followed by the given representation. -/
theorem neutral_iff_range [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (hc : Z.IsRepresentedBy c) (hj : IsClosedSubgroup j) :
    IsNeutralRepresentative Z j ↔
      SubgroupFunctor.range j = SubgroupFunctor.range (identityComponentι C ≫ c) := by
  constructor
  · rintro ⟨hH, B, b, a, hb, ha, rfl⟩
    let e := hb.isoOfIsRepresentedBy hc
    have he : e.hom ≫ c = b := hb.isoOfIsRepresentedBy_hom_comp hc
    have := isIso_left_of_iso e
    have : IsOpenImmersion (a ≫ e.hom).hom.hom.left := by
      change IsOpenImmersion (a.hom.hom.left ≫ e.hom.hom.hom.left)
      infer_instance
    have : IsClosedImmersion (a ≫ e.hom).hom.hom.left :=
      isClosedImmersion_of_isOpenImmersion_of_field (a ≫ e.hom)
    let f := IdentityComponent.isoOfIsOpenImmersion C (a ≫ e.hom)
    have hf : f.hom ≫ identityComponentι C = a ≫ e.hom :=
      IdentityComponent.isoOfIsOpenImmersion_hom_identityComponentι C _
    rw [← SubgroupFunctor.range_iso_comp f (identityComponentι C ≫ c), ← Category.assoc,
      hf, Category.assoc, he]
  · intro h
    have hm : Mono c.hom.hom := hc.1
    have h1 : (SubgroupFunctor.range (identityComponentι C ≫ c)).IsRepresentedBy j :=
      ⟨hj.mono_overHom, h⟩
    have h2 : (SubgroupFunctor.range (identityComponentι C ≫ c)).IsRepresentedBy
        (identityComponentι C ≫ c) := by
      refine ⟨?_, rfl⟩
      rw [Grp.comp_hom_hom]
      infer_instance
    let e := h1.isoOfIsRepresentedBy h2
    have he : e.hom ≫ identityComponentι C ≫ c = j := h1.isoOfIsRepresentedBy_hom_comp h2
    have := isIso_left_of_iso e
    refine ⟨?_, C, c, e.hom ≫ identityComponentι C, hc, ?_, (Category.assoc _ _ _).trans he⟩
    · exact e.hom.hom.hom.left.homeomorph.connectedSpace_iff.mpr inferInstance
    · change IsOpenImmersion (e.hom.hom.hom.left ≫ (identityComponentι C).hom.hom.left)
      infer_instance

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- A smooth closed subgroup included with the full tangent space contains the identity
component. The comparison uses actual dual-number points. -/
private theorem neutralRange_of_le [Smooth C.X.hom] [IsAffineHom C.X.hom]
    [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (hc : Z.IsRepresentedBy c) (hcc : IsClosedSubgroup c)
    (hj : W.IsRepresentedBy j) (hjc : IsClosedSubgroup j)
    (hle : W ≤ Z) (ht : Z.lie k ≤ W.lie k) :
    SubgroupFunctor.range (identityComponentι H ≫ j) =
      SubgroupFunctor.range (identityComponentι C ≫ c) := by
  let f := hj.homOfLe hc hle
  have hf : f ≫ c = j := hj.homOfLe_comp hc hle
  have hfc : IsClosedSubgroup f := hj.homOfLe_isClosedSubgroup hc hle hjc hcc
  have hm : Mono c.hom.hom := hc.1
  have hm' : Mono j.hom.hom := hj.1
  have ho : IsOpenImmersion f.hom.hom.left := by
    refine isOpenImmersion_of_fullLie f hfc fun X => ?_
    have hX : Additive.ofMul (Lie.targetMap c k X) ∈ Z.lie k := by
      rw [SubgroupFunctor.mem_lie, ← hc.2]
      exact SubgroupFunctor.mem_range.mpr ⟨X.val, rfl⟩
    have hY := ht hX
    rw [SubgroupFunctor.mem_lie, ← hj.2] at hY
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hY
    refine ⟨⟨y, mem_lieKernel_of_comp j y ?_⟩, ?_⟩
    · rw [hy]
      exact (Lie.targetMap c k X).property
    · apply (cancel_mono c.hom.hom).mp
      rw [Category.assoc, ← Grp.comp_hom_hom, hf]
      exact hy
  apply (neutral_iff_range hc ((IdentityComponent.isClosedSubgroup_identityComponentι H).comp hjc)).mp
  refine ⟨inferInstance, C, c, identityComponentι H ≫ f, hc, ?_, ?_⟩
  · change IsOpenImmersion ((identityComponentι H).hom.hom.left ≫ f.hom.hom.left)
    infer_instance
  · rw [Category.assoc, hf]

/-- Equal Lie images force equal neutral subgroups in characteristic zero. -/
theorem neutralRange_of_lie_eq [CharZero k] [Smooth C.X.hom] [IsAffineHom C.X.hom]
    [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (hc : Z.IsRepresentedBy c) (hcc : IsClosedSubgroup c)
    (hj : W.IsRepresentedBy j) (hjc : IsClosedSubgroup j)
    (ht : Z.lie k = W.lie k) :
    SubgroupFunctor.range (identityComponentι C ≫ c) =
      SubgroupFunctor.range (identityComponentι H ≫ j) := by
  have hcl := isClosedSubgroup_subgroupIntersectionHom hcc hjc
  have hrep : (Z ⊓ W).IsRepresentedBy (subgroupIntersectionHom c j) := by
    rw [← hc.2, ← hj.2]
    exact isRepresentedBy_subgroupIntersectionHom hcc hjc
  have := hcl.isAffineHom
  have := affineCartierSmooth k _ hcl.isAffineHom hcl.locallyOfFiniteType
  exact (neutralRange_of_le hc hcc hrep hcl (fun _ _ hx => hx.1)
    (fun _ hx => ⟨hx, ht.le hx⟩)).symm.trans
    (neutralRange_of_le hj hjc hrep hcl (fun _ _ hx => hx.2) (fun _ hx => ⟨ht.ge hx, hx⟩))

local instance extendedAffine (K : Type u) [Field K] [Algebra k K] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

private theorem mem_extendedLieSubmodule_iff (K : Type u) [Field K] [Algebra k K]
    (V : Submodule k (Additive (lieKernel G k))) (x : Additive (lieKernel G k)) :
    Lie.schemeScalarExtension (K := K) G ((1 : K) ⊗ₜ[k] x) ∈
      extendedLieSubmodule (K := K) G V ↔ x ∈ V := by
  refine ⟨fun hx => ?_, fun hx => Submodule.subset_span ⟨x, hx, rfl⟩⟩
  apply Lie.AdBaseChange.mem_of_one_tmul_mem_baseChange K
  let e := Lie.schemeScalarExtension (K := K) G
  have hle : extendedLieSubmodule (K := K) G V ≤ (V.baseChange K).comap e.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    change e.symm (e ((1 : K) ⊗ₜ[k] y)) ∈ V.baseChange K
    rw [e.symm_apply_apply, Submodule.baseChange_eq_span]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := hle hx
  change e.symm (e ((1 : K) ⊗ₜ[k] x)) ∈ V.baseChange K at hh
  rwa [e.symm_apply_apply] at hh

end Comparison

/-- The comparison can be made over an arbitrary field extension. -/
theorem neutralTangent : NeutralTangentStatement.{u} := by
  intro k K _ _ _ _ G _ _ Z W C Q c q hc hcc hq hqc b ht
  have := hcc.isAffineHom
  have := hqc.isAffineHom
  have := affineCartierSmooth k _ hcc.isAffineHom hcc.locallyOfFiniteType
  have := affineCartierSmooth k _ hqc.isAffineHom hqc.locallyOfFiniteType
  change tangentSubmodule (Z.baseChange (algebraBaseMap k K)) =
    tangentSubmodule (W.baseChange (algebraBaseMap k K)) at ht
  rw [tangentSubmodule_baseChange c hc, tangentSubmodule_baseChange q hq] at ht
  have h : Z.lie k = W.lie k := by
    change tangentSubmodule Z = tangentSubmodule W
    apply Submodule.ext
    intro x
    rw [← mem_extendedLieSubmodule_iff K (tangentSubmodule Z) x, ht,
      mem_extendedLieSubmodule_iff]
  refine ⟨h, fun D _ i hi => ?_⟩
  rw [neutral_iff_range hc hi, neutral_iff_range hq hi, neutralRange_of_lie_eq hc hcc hq hqc h]

end Langlands.Stabilization.Singular
