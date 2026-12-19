import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa
import Langlands.GroupScheme.IntegralModel.IwasawaCellDynamic
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothHomExtensionProof
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.IntegralModel.DynamicLimitIntegrality
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Dynamic.CentralizerRestriction
import Langlands.GroupScheme.Reductive.BaseChange

/-! # Iwasawa decomposition along a central cocharacter of a Levi subgroup: proof

The central cocharacter `ν` of `M` extends to a cocharacter of the reductive model `ℳ`: over the
integers of the maximal unramified extension it factors through a split maximal torus of the
model, and the extension descends by `unramifiedSmoothHomExtension`. Composed with the model
morphism `ℳ ⟶ 𝒢` it gives a cocharacter `λ` of `𝒢` with generic fibre `ν ≫ m`. The Iwasawa
covering `P_G(λ)(F) 𝒢(𝒪) = G(F)` and the limit decomposition of `P_G(λ)(F)` give the Iwasawa
decomposition; integrality follows from limits of integral points of the integral dynamic
parabolic. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

section Split

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- A homomorphism of generic groups from a model whose group is isomorphic to the
multiplicative group, which factors through the generic fibre of a split torus of the target
model, extends to the models. -/
theorem nonempty_hom_comp_genericTorusMap {G H : GroupScheme (Spec (CommRingCat.of K))}
    (P : IntegralModel R K G) (ε : P.group ≅ (Gm (Spec (CommRingCat.of R))).toGrp)
    (N : IntegralModel R K H) (T : CommGroupScheme (Spec (CommRingCat.of R)))
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ N.group)
    (ψ : G ⟶ ((CommGroupScheme.baseChange (Spec.algebraMap R K)).obj T).toGrp) :
    Nonempty (P.Hom N (ψ ≫ N.genericTorusMap T i)) := by
  obtain ⟨χ, hχ, -⟩ := hT.existsUnique_baseChangeCocharacter (Spec.algebraMap R K) T
    ((Gm.baseChangeIso (Spec.algebraMap R K)).inv ≫
      (GroupScheme.baseChange (Spec.algebraMap R K)).map ε.inv ≫ P.genericIso.hom ≫ ψ)
  refine ⟨⟨ε.hom ≫ CommGroupScheme.groupHom χ ≫ i, ?_⟩⟩
  let ψ' : G ⟶ (GroupScheme.baseChange (Spec.algebraMap R K)).obj T.toGrp := ψ
  have hχ' : (GroupScheme.baseChange (Spec.algebraMap R K)).map (CommGroupScheme.groupHom χ) =
      (GroupScheme.baseChange (Spec.algebraMap R K)).map ε.inv ≫ P.genericIso.hom ≫ ψ' := by
    have h := congrArg (fun k => (Gm.baseChangeIso (Spec.algebraMap R K)).hom ≫ k) hχ
    simp only [Dynamic.baseChangeCocharacter, Iso.hom_inv_id_assoc] at h
    exact h
  show (GroupScheme.baseChange (Spec.algebraMap R K)).map
      (ε.hom ≫ CommGroupScheme.groupHom χ ≫ i) ≫ N.genericIso.hom =
    P.genericIso.hom ≫ ψ' ≫ (GroupScheme.baseChange (Spec.algebraMap R K)).map i ≫
      N.genericIso.hom
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    reassoc_of% hχ']
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, ε.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

end Split

/-- If a homomorphism `m` represents the dynamic centralizer of `ν ≫ m`, then every point of the
source of `m` centralizes `ν`. -/
theorem mem_centralizer_of_isRepresentedBy {S : Scheme} {G M : GroupScheme S} (m : M ⟶ G)
    (ν : (Gm S).toGrp ⟶ M) (hZ : (Dynamic.centralizer (ν ≫ m)).IsRepresentedBy m)
    {T : Over S} (g : T ⟶ M.X) : g ∈ (Dynamic.centralizer ν).carrier T := by
  have : Mono m.hom.hom := hZ.1
  rw [← Dynamic.mem_centralizer_comp_iff m ν g, ← hZ.2]
  exact SubgroupFunctor.mem_range.2 ⟨g, rfl⟩

open Langlands.LocalGalois.Separable GaloisPointComparison

/-- A cocharacter of the generic fibre of a reductive model over `𝒪[F]` that is central (every
point centralizes it) extends to a cocharacter of the model. -/
theorem exists_cocharacter_of_central {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {M : GroupScheme (Spec (CommRingCat.of F))}
    (ℳ : IntegralModel ↥𝒪[F] F M) (hℳ : IsReductive ℳ.group)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M)
    (hν : ∀ (T : Over (Spec (CommRingCat.of F))) (g : T ⟶ M.X),
      g ∈ (Dynamic.centralizer ν).carrier T) :
    ∃ χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ ℳ.group, ℳ.genericCocharacter χ = ν := by
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  have hG : IsConnectedReductive M :=
    IsConnectedReductive.of_iso ℳ.genericIso.symm (hℳ.isConnectedReductive_algebraMap F)
  have hsp := hℳ.isConnectedReductive_algebraMap 𝓀[F]
  obtain ⟨T, i, hT, -, hmax, -⟩ := ℳ.exists_isMaximalSplitTorus_baseChangeUnramified hG hsp
  have hGL : IsConnectedReductive (baseChanged F (inertiaFixedField F) M) :=
    IsConnectedReductive.of_iso ℳ.baseChangeUnramified.genericIso.symm
      ((ℳ.isReductive_baseChangeUnramified hG hsp).isConnectedReductive_algebraMap
        (inertiaFixedField F))
  set j := ℳ.baseChangeUnramified.genericTorusMap T i with hj
  have hcent := maximalTorusCentralizer (inertiaFixedField F) _ hGL _ j hmax
  have hrep : (SubgroupFunctor.range j).IsRepresentedBy j := by
    refine ⟨?_, rfl⟩
    have : IsClosedImmersion j.hom.hom.left := hmax.2.1
    exact Over.mono_of_mono_left _
  set b := baseMap F (inertiaFixedField F) with hb
  let νL := Dynamic.baseChangeCocharacter b ν
  have hle : SubgroupFunctor.range νL ≤ torusCentralizer j := by
    intro U g hg
    obtain ⟨t', rfl⟩ := SubgroupFunctor.mem_range.1 hg
    rw [mem_torusCentralizer]
    intro V a t
    have hc : t ≫ j.hom.hom ∈ (Dynamic.centralizer νL).carrier V := by
      rw [Dynamic.centralizer_baseChange]
      exact hν _ _
    simpa only [Category.assoc] using
      (Dynamic.commute_cocharacter_of_mem_centralizer νL hc (a ≫ t')).symm
  rw [hcent] at hle
  have hψ := hrep.factorHom_comp νL hle
  obtain ⟨Φ⟩ := nonempty_hom_comp_genericTorusMap (multiplicative ↥𝒪[F] F).baseChangeUnramified
    (Gm.baseChangeIso (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))) ℳ.baseChangeUnramified T
    hT i ((Gm.baseChangeIso b).hom ≫ hrep.factorHom νL hle)
  have hΦ : ((Gm.baseChangeIso b).hom ≫ hrep.factorHom νL hle) ≫ j =
      (GroupScheme.baseChange b).map ν := by
    rw [Category.assoc, hψ]
    exact Iso.hom_inv_id_assoc _ _
  rw [hΦ] at Φ
  obtain ⟨φ⟩ := unramifiedSmoothHomExtension F _ M ν (multiplicative ↥𝒪[F] F) ℳ
    (multiplicative_isSmooth _ _) (fun g hg => Φ.map_mem_integralPoints hg)
  let χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ ℳ.group := φ.hom
  refine ⟨χ, ?_⟩
  have h : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map χ ≫ ℳ.genericIso.hom =
      (Gm.baseChangeIso (Spec.algebraMap ↥𝒪[F] F)).hom ≫ ν := φ.generic_comm
  change (Gm.baseChangeIso (Spec.algebraMap ↥𝒪[F] F)).inv ≫
    (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map χ ≫ ℳ.genericIso.hom = ν
  rw [h]
  exact Iso.inv_hom_id_assoc _ _

end Langlands.GroupScheme.IntegralModel

namespace Langlands.GroupScheme

open IntegralModel
open scoped Pointwise

/-- **Iwasawa decomposition and integrality along a central cocharacter of a Levi subgroup.**
Every `g ∈ G(F)` is `u m(x) k` with `u ∈ U_G(ν)(F)`, `x ∈ M(F)`, `k ∈ 𝒢(𝒪)`, and
`u m(x) ∈ 𝒢(𝒪)` forces `x ∈ ℳ(𝒪)`. -/
theorem leviCocharacterIwasawa : LeviCocharacterIwasawaStatement.{u} := by
  intro F _ _ _ _ G M 𝒢 ℳ m h𝒢 hℳ ⟨φ𝒢⟩ hcomap ν hZ
  obtain ⟨χ, hχ⟩ := exists_cocharacter_of_central ℳ hℳ ν
    (fun T g => mem_centralizer_of_isRepresentedBy m ν hZ g)
  let lam : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ 𝒢.group := χ ≫ φ𝒢.hom
  have hlam : 𝒢.genericCocharacter lam = ν ≫ m := by
    rw [← hχ]
    simp only [lam, genericCocharacter, Dynamic.baseChangeCocharacter,
      CategoryTheory.Functor.map_comp, Category.assoc, φ𝒢.generic_comm]
  have hG : IsConnectedReductive G :=
    IsConnectedReductive.of_iso 𝒢.genericIso.symm (h𝒢.isConnectedReductive_algebraMap F)
  have hsp := h𝒢.isConnectedReductive_algebraMap 𝓀[F]
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine ⟨fun g => ?_, fun u hu x hux => ?_⟩
  · have hg : g ∈ Set.range (rationalPoints.map (𝒢.cellParabolicHom lam)) *
        (𝒢.integralPoints : Set (rationalPoints G)) := by
      rw [𝒢.cellIwasawa lam hG hsp]
      trivial
    obtain ⟨p, ⟨w, rfl⟩, k, hk, rfl⟩ := hg
    have hp : rationalPoints.map (𝒢.cellParabolicHom lam) w ∈
        (Dynamic.parabolic (ν ≫ m)).carrier (Over.mk (𝟙 _)) := by
      rw [← hlam, ← (𝒢.isRepresentedBy_cellParabolicHom lam).2]
      exact SubgroupFunctor.mem_range.2 ⟨w, rfl⟩
    obtain ⟨e, he⟩ := (Dynamic.mem_parabolic (ν ≫ m)).1 hp
    have hl : Dynamic.HasLimit (ν ≫ m) (rationalPoints.map (𝒢.cellParabolicHom lam) w)
        (Dynamic.evalZero e) := ⟨e, he, rfl⟩
    have hlZ := hl.mem_centralizer
    have hlm := hlZ
    rw [← hZ.2] at hlm
    obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.1 hlm
    refine ⟨x, rationalPoints.map (𝒢.cellParabolicHom lam) w * (Dynamic.evalZero e)⁻¹, ?_, k,
      hk, ?_⟩
    · have h := Dynamic.HasLimit.mul (ν ≫ m) hl
        (Dynamic.HasLimit.inv (ν ≫ m) (Dynamic.hasLimit_of_mem_centralizer (ν ≫ m) hlZ))
      rw [mul_inv_cancel] at h
      exact (Dynamic.mem_unipotent (ν ≫ m)).2 h
    · have hx' : rationalPoints.map m x = Dynamic.evalZero e := hx
      rw [hx', inv_mul_cancel_right]
  · have hw : u ∈ (Dynamic.unipotent (𝒢.genericCocharacter lam)).carrier (Over.mk (𝟙 _)) := by
      rw [hlam]
      exact hu
    have hy : rationalPoints.map m x ∈
        (Dynamic.centralizer (𝒢.genericCocharacter lam)).carrier (Over.mk (𝟙 _)) := by
      rw [hlam, ← hZ.2]
      exact SubgroupFunctor.mem_range.2 ⟨x, rfl⟩
    rw [← hcomap]
    exact mem_integralPoints_of_unipotent_mul 𝒢 lam hw hy hux

end Langlands.GroupScheme
