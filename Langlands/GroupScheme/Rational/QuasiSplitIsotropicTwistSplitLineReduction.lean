import Langlands.GroupScheme.Absolute.CocharacterDescentGroup
import Langlands.GroupScheme.Absolute.FixedTorusDynamicGalois
import Langlands.GroupScheme.Absolute.GeometricBorelBaseChange
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Descent.LocalGaloisInvariant
import Langlands.GroupScheme.LocalGroupIsoBaseChangeNaturality
import Langlands.GroupScheme.Rational.BorelCocharacterConjugacy
import Langlands.GroupScheme.Rational.IsotropicTwistSplitLineReduction
import Langlands.GroupScheme.Rational.IsotropicTwistSplitLineTransport
import Langlands.GroupScheme.Reductive.StarActionQuasiSplitProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof

/-! # Split-line reduction for isotropic inner twists of quasi-split groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Transport

variable {S U : Scheme.{u}} (b : U ⟶ S) {G H : GroupScheme S}

private theorem normalized_transport_points (φ : LocalGroupIso G H (Over.mk b))
    (m : (Gm S).toGrp ⟶ H) (T : Over U) (t : T ⟶ (Gm U).X) :
    baseChangePointsEquiv b G T
      (t ≫ ((Gm.baseChangeIso b).inv ≫ φ.transportedCocharacter m).hom.hom) =
    (φ.toFun (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T)).symm
      ((Gm.pointsEquiv S ((Over.map b).obj T)).symm (Gm.pointsEquiv U T t) ≫ m.hom.hom) := by
  rw [LocalGroupIso.transportedCocharacter, LocalGroupIso.comp_comp_hom,
    LocalGroupIso.comp_comp_hom]
  erw [φ.toBaseChangeIso_inv_points]
  rw [baseChangePointsEquiv_comp]
  have ht : baseChangePointsEquiv b (Gm S).toGrp T
      (t ≫ (Gm.baseChangeIso b).inv.hom.hom) =
      (Gm.pointsEquiv S ((Over.map b).obj T)).symm (Gm.pointsEquiv U T t) := by
    apply (Gm.pointsEquiv S ((Over.map b).obj T)).injective
    rw [MulEquiv.apply_symm_apply]
    exact Gm.baseChangeUnitsEquiv_baseChangeIso_inv b T t
  erw [ht]

private theorem transportedCocharacter_homConjugate (φ : LocalGroupIso G H (Over.mk b))
    {ξ : Cocycle G (Over.mk b)}
    (hφ : φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ)
    (m : (Gm S).toGrp ⟶ H) (a : U ⟶ U) (ha : a ≫ b = b) :
    let χ := (Gm.baseChangeIso b).inv ≫ φ.transportedCocharacter m
    HomConjugate (transportCocharacter b a ha G χ) χ := by
  dsimp only
  apply (homConjugate_iff_points _ _).mpr
  let q := LocalGroupIso.coverMap b a ha
  refine ⟨(baseChangeBasePointsEquiv b G).symm (ξ.toFun (𝟙 _) q), fun T t => ?_⟩
  apply (baseChangePointsEquiv b G T).injective
  let r := (descentTestIso b a ha T).hom
  let T' := (Over.map a).obj T
  let c : (Over.map b).obj T ⟶ Over.mk b :=
    LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T
  let c' : (Over.map b).obj T' ⟶ Over.mk b :=
    LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T'
  have hpoint : baseChangePointsEquiv b G T
      (((GroupScheme.baseChange b).obj G).constantPoint
        ((baseChangeBasePointsEquiv b G).symm (ξ.toFun (𝟙 _) q)) T) =
      c ≫ ξ.toFun (𝟙 _) q := by
    calc
      _ = c ≫ (baseChangeBasePointsEquiv b G)
          ((baseChangeBasePointsEquiv b G).symm (ξ.toFun (𝟙 _) q)) :=
        LocalGroupIso.baseChangePointsEquiv_constantSection (U := Over.mk b) _ T
      _ = _ := by rw [MulEquiv.apply_symm_apply]
  rw [map_mul, map_mul, map_inv, hpoint, transportCocharacter_points,
    normalized_transport_points, normalized_transport_points, MulEquiv.apply_symm_apply]
  let t₀ := (Gm.pointsEquiv S ((Over.map b).obj T)).symm (Gm.pointsEquiv U T t)
  let t₁ := (Gm.pointsEquiv S ((Over.map b).obj T')).symm (Gm.pointsEquiv U T t)
  have hunit : r ≫ t₁ = t₀ := by
    apply (Gm.pointsEquiv S ((Over.map b).obj T)).injective
    rw [Gm.pointsEquiv_naturality]
    dsimp only [t₁, t₀]
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    change Units.map (𝟙 T.left : T.left ⟶ T.left).appTop.hom.toMonoidHom _ = _
    simp
  have hval : r ≫ (φ.toFun c').symm (t₁ ≫ m.hom.hom) =
      (φ.toFun (c ≫ q)).symm (t₀ ≫ m.hom.hom) := by
    calc
      _ = (φ.toFun (r ≫ c')).symm (r ≫ (t₁ ≫ m.hom.hom)) :=
        (φ.symm.naturality r c' (t₁ ≫ m.hom.hom)).symm
      _ = _ := by
        rw [show r ≫ c' = c ≫ q from LocalGroupIso.testPoint_descent b a ha T,
          ← Category.assoc, hunit]
  have hξ : ξ.toFun c (c ≫ q) = c ≫ ξ.toFun (𝟙 _) q := by
    simpa only [Category.comp_id] using ξ.naturality c (𝟙 _) q
  change (c ≫ ξ.toFun (𝟙 _) q) *
    (r ≫ (φ.toFun c').symm (t₁ ≫ m.hom.hom)) *
      (c ≫ ξ.toFun (𝟙 _) q)⁻¹ = (φ.toFun c).symm (t₀ ≫ m.hom.hom)
  rw [hval, ← hξ]
  apply (φ.toFun c).injective
  rw [MulEquiv.apply_symm_apply]
  simpa only [AutomorphicAction.conjugation_act, Grp.id_hom_hom, Category.comp_id,
    MulEquiv.apply_symm_apply] using hφ c (c ≫ q) ((φ.toFun (c ≫ q)).symm (t₀ ≫ m.hom.hom))

end Transport

/-- An isotropic inner twist of a quasi-split group admits a split-line
centralizer reduction on the supplied finite Galois cover. -/
def QuasiSplitIsotropicTwistSplitLineReductionOnCoverStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {G H : GroupScheme (Spec (CommRingCat.of K))}, IsQuasiSplit G →
    ∀ {ξ : Cocycle G (GaloisCocycle.cover K L)}
      (φ : LocalGroupIso G H (GaloisCocycle.cover K L)),
      φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ →
      ∀ (m : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H), IsClosedSubgroup m →
      ∃ (g : GaloisCocycle.cover K L ⟶ G.X) (ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G),
        IsClosedSubgroup ν ∧
          ∀ {Z : Over (Spec (CommRingCat.of K))} (a b : Z ⟶ GaloisCocycle.cover K L),
            (ξ.twist g).toFun a b ∈ (torusCentralizer ν).carrier Z

theorem quasiSplitIsotropicTwistSplitLineReductionOnCover :
    QuasiSplitIsotropicTwistSplitLineReductionOnCoverStatement.{u} := by
  intro K L _ _ _ _ _ G H hqs ξ φ hφ m hm
  let b := algebraBaseMap K L
  let bc := GroupScheme.baseChange b
  let Gₗ := bc.obj G
  let χ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ Gₗ :=
    (Gm.baseChangeIso b).inv ≫ φ.transportedCocharacter m
  have hG := hqs.isConnectedReductive
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨B, j, hj⟩ := hqs.exists_isGeometricBorelSubgroup
  obtain ⟨T, f, hi⟩ :=
    StarActionQuasiSplit.exists_isMaximalTorus_comp_of_isGeometricBorel hG hj
  let i := f ≫ j
  let Tₗ := (CommGroupScheme.baseChange b).obj T
  let iₗ : Tₗ.toGrp ⟶ Gₗ := bc.map i
  let jₗ := bc.map j
  have hGₗ : IsConnectedReductive Gₗ := connectedReductiveFieldExtensionStatement K L G hG
  have hjₗ : IsGeometricBorelSubgroup jₗ := hj.baseChange hG b
  have hiₗ : IsMaximalTorus iₗ := maximalTorusBaseChangeForward K L G T i hi
  have hfₗ : bc.map f ≫ jₗ = iₗ := (bc.map_comp f j).symm
  obtain ⟨dominant, unique⟩ := borelCocharacterConjugacy L hGₗ hjₗ hiₗ (bc.map f) hfₗ
  obtain ⟨g, ζ, hg, hζ⟩ := dominant χ
  let ψ := CommGroupScheme.groupHom ζ ≫ iₗ
  have hconj : HomConjugate χ ψ := ⟨g, hg⟩
  have hfixed : GaloisCocharacterDescent.IsInvariant K L G ψ := by
    intro σ
    let a := galoisBaseMap K L σ
    let ha : a ≫ b = b := galoisBaseMap_over K L σ
    let ζσ := cocharacterLattice.transport b a ha T ζ
    have htransport : CommGroupScheme.groupHom ζσ ≫ iₗ =
        transportCocharacter b a ha G ψ :=
      cocharacterLattice.groupHom_transport_comp b a ha T i ζ
    have hdom : SubgroupFunctor.range jₗ ≤ Dynamic.parabolic (CommGroupScheme.groupHom ζσ ≫ iₗ) := by
      rw [htransport, Dynamic.parabolic_transportCocharacter_eq_descentTransport]
      have hle := SubgroupFunctor.comap_mono (f := (descentBaseChangeIso b a ha G).inv)
        (SubgroupFunctor.baseChange_mono a hζ)
      change SubgroupFunctor.descentTransport b a ha G (SubgroupFunctor.range jₗ) ≤
        SubgroupFunctor.descentTransport b a ha G (Dynamic.parabolic ψ) at hle
      rw [← show (SubgroupFunctor.range j).baseChange b = SubgroupFunctor.range jₗ from
        SubgroupFunctor.range_baseChange b j, SubgroupFunctor.descentTransport_baseChange,
        SubgroupFunctor.range_baseChange] at hle
      exact hle
    have hover : HomConjugate (transportCocharacter b a ha G χ) χ :=
      transportedCocharacter_homConjugate b φ hφ m a ha
    obtain ⟨p, hp⟩ :=
      ((hconj.transportCocharacter b a ha G).symm.trans hover).trans hconj
    have hp' : (CommGroupScheme.groupHom ζσ ≫ iₗ) ≫ (Gₗ.innerIso p).hom = ψ := by
      rw [htransport]
      exact hp
    have hζeq : ζσ = ζ := unique ζσ ζ p hdom hζ hp'
    exact htransport.symm.trans (congrArg (fun z => CommGroupScheme.groupHom z ≫ iₗ) hζeq)
  let ν := GaloisCocharacterDescent.descend K L G ψ hfixed
  obtain ⟨p, hp⟩ := hconj.symm
  have hp' : bc.map ν ≫ (Gₗ.innerIso p).hom = φ.transportedCocharacter m := by
    apply (cancel_epi (Gm.baseChangeIso b).inv).mp
    rw [← Category.assoc]
    exact (congrArg (fun z => z ≫ (Gₗ.innerIso p).hom)
      (GaloisCocharacterDescent.baseChange_descend K L G ψ hfixed)).trans hp
  let : Flat (GaloisCocycle.cover K L).hom := (fieldExtension_fpqc K L).2.1
  let : Surjective (GaloisCocycle.cover K L).hom := (fieldExtension_fpqc K L).1
  let : LocallyOfFinitePresentation (GaloisCocycle.cover K L).hom := by
    change LocallyOfFinitePresentation b
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
  exact ⟨baseChangeBasePointsEquiv b G p, ν,
    φ.isClosedSubgroup_of_transportedCocharacter_conjugate hm ν p hp',
    fun a b => φ.twist_mem_torusCentralizer_of_conjugate m hφ ν p hp' a b⟩

/-- The permitted finite Galois refinement can be taken to be the identity. -/
theorem isotropicTwistSplitLineReduction : IsotropicTwistSplitLineReductionStatement.{u} := by
  intro K _ G _ _ hqs L _ _ _ _ ξ H φ _ hφ m hm
  obtain ⟨g, ν, hν, hmem⟩ := quasiSplitIsotropicTwistSplitLineReductionOnCover K L hqs φ hφ m hm
  have hid : GaloisCocycle.coverMap K L L = 𝟙 _ := by
    change (algSpec (CommRingCat.of K)).map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom K L L)).op = 𝟙 _
    have halg : IsScalarTower.toAlgHom K L L = AlgHom.id K L := by
      ext x
      exact Algebra.algebraMap_self_apply x
    rw [halg]
    exact (algSpec (CommRingCat.of K)).map_id _
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, g, ν, hν, fun a b => ?_⟩
  simpa only [Cocycle.twist, Cocycle.refine_toFun, hid, Category.comp_id] using hmem a b

end Langlands.GroupScheme
