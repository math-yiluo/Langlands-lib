import Langlands.Geometry.Building.KPMoyPrasadComparisonSquares
import Langlands.Geometry.Building.KPMoyPrasadCongruenceRootAgreement
import Langlands.Geometry.Building.KPMoyPrasadEquivarianceTransport
import Langlands.Geometry.Building.KPMoyPrasadMatchedApartment
import Langlands.Geometry.Building.KPMoyPrasadProductEquivarianceCases
import Langlands.Geometry.Building.KPMoyPrasadRootModelTransport
import Langlands.Geometry.Building.KPMoyPrasadTorusSquare
import Langlands.Geometry.Building.KPMoyPrasadUnitaryChartTransport
import Langlands.Geometry.Building.MoyPrasadOrderedEmbedding

/-! # The product square from the torus and root comparisons -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {B B' : BuildingData F H}
  {hT : IsTorus B.centralizer.Z} {hT' : IsTorus B'.centralizer.Z}

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F

/-- A root comparison that commutes with the root congruence comparison of a datum whose
source model and level are given up to equality sends a point of the congruence subgroup to
the class of the differential of a representative of its congruence–Lie value. -/
theorem root_value_of_congruenceData {x' : B'.Apartment} {a' : B'.IndivisibleRoot}
    {r s : ℝ≥0} {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    {j' : U ⟶ H} {ρ' : B'.MoyPrasadRootHom hT' x' a' r s}
    (D' : B'.MoyPrasadRootCongruenceData x' a' r s j')
    (hcomm' : MoyPrasadHom.Commutes (rationalPoints.map j') (GenericLie.map O j').toAddMonoidHom
      (D'.hom B' x') ρ')
    {N : IntegralModel O K U} {n : ℕ+} (hsrc : D'.source = N) (hn : D'.n = n)
    (hN : N.IsSmooth) (hnn : n ≤ n + n) (hmm : ((n + n : ℕ+) : ℕ) ≤ 2 * (n : ℕ))
    (z : N.congruenceSubgroupAt n) (Z : N.lieLatticeAt n)
    (hZ : N.congruenceLieHom hN hnn hmm z = Multiplicative.ofAdd (Submodule.Quotient.mk Z))
    (u' : B'.rootBlockSubgroup x' r a'.1)
    (hu' : (u' : rationalPoints H) = rationalPoints.map j' z.val)
    (A' : (B'.moyPrasadRootBlockLie hT' x' a' r).toAddSubgroup)
    (hA' : A'.val = GenericLie.map O j' Z.val) :
    ρ' u' = Multiplicative.ofAdd (QuotientAddGroup.mk A') := by
  subst hsrc hn
  exact hcomm' z u' hu' ⟨Z.val, Z.2⟩ A' hA' (D'.hom_eq_mk_of_congruenceLieHom hnn hmm z Z hZ)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
/-- A root model admissible at the source gives common representatives for the two
product maps on the corresponding root factor. -/
theorem IsMoyPrasadProductHom.root_representatives_of_congruenceData
    {θ : H ≅ H} (e : B.S ≅ B'.S)
    (he : B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)
    {x : B.Apartment}
    {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT')}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    {φ' : B'.UnramifiedMoyPrasadHom hT' (B.apartmentComparison B' e θ he x) r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hφ' : B'.IsMoyPrasadProductHom hT' (B.apartmentComparison B' e θ he x) hr hrs hs hWeak' φ')
    (a : B.IndivisibleRoot) {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    {j : U ⟶ H} (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (D : B.MoyPrasadRootCongruenceData x a r s j)
    (g : B.minimalCongruentMoyPrasad hT x r)
    (g' : B'.minimalCongruentMoyPrasad hT' (B.apartmentComparison B' e θ he x) r)
    (hgg' : (g' : rationalPoints H) = rationalPoints.map θ.hom g)
    (hg : (g : rationalPoints H) ∈ B.rootBlockSubgroup x r a.1) :
    ∃ (X : (B.moyPrasadDepthLie hT x r).toAddSubgroup)
      (Y : (B'.moyPrasadDepthLie hT' (B.apartmentComparison B' e θ he x) r).toAddSubgroup),
      Y.val = GenericLie.map O θ.hom X.val ∧
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
      φ' g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  refine (hφ.2 a).elim fun ρ hobt1 => ?_
  have hρ := hobt1.1
  have hinc := hobt1.2
  refine (hφ'.2 (B.compareIndivisibleRoot B' e θ he a)).elim fun ρ' hobt2 => ?_
  have hρ' := hobt2.1
  have hinc' := hobt2.2
  have hρ1 := hρ.1
  have hρ'1 := hρ'.1
  have hobt3 := (@hρ1 U ‹IsAffineHom U.X.hom› j hj D)
  have hL := hobt3.1
  have hcomm := hobt3.2.2
  have hj' : (RelativeRoot.subgroup B'.i
      (B.compareIndivisibleRoot B' e θ he a).1).IsRepresentedBy (j ≫ θ.hom) :=
    B.isRepresentedBy_comparison B' e θ he hj
  refine (show ∃ D' : B'.MoyPrasadRootCongruenceData
      (B.apartmentComparison B' e θ he x) (B.compareIndivisibleRoot B' e θ he a) r s
      (j ≫ θ.hom), D'.source = D.source ∧ D'.n = D.n from
        ⟨D.compare B B' e θ he, rfl, rfl⟩).elim fun D' hobt4 => ?_
  have hsrc := hobt4.1
  have hn := hobt4.2
  have hobt5 := (@hρ'1 U ‹IsAffineHom U.X.hom› (j ≫ θ.hom) hj' D')
  have hL' := hobt5.1
  have hcomm' := hobt5.2.2
  have hg₀ : (g : rationalPoints H) ∈
      (D.source.congruenceSubgroupAt D.n).map (rationalPoints.map j) := by
    rw [D.source_congruence]
    exact hg
  refine (Subgroup.mem_map.mp hg₀).elim fun g₀ hobt6 => ?_
  have hg₀ := hobt6.1
  have hzg := hobt6.2
  refine (show ∃ z : D.source.congruenceSubgroupAt D.n, z.val = g₀ from
    ⟨⟨g₀, hg₀⟩, rfl⟩).elim fun z hzv => ?_
  subst hzv
  have hz' : z.val ∈ D'.source.congruenceSubgroupAt D'.n := by
    rw [hsrc, hn]
    exact hg₀
  have hg₁' : (g' : rationalPoints H) = rationalPoints.map (j ≫ θ.hom) z.val := by
    rw [rationalPoints.map_comp_apply, show rationalPoints.map j z.val = g.val from hzg]
    exact hgg'
  have hg' : (g' : rationalPoints H) ∈ B'.rootBlockSubgroup (B.apartmentComparison B' e θ he x) r
      (B.compareIndivisibleRoot B' e θ he a).1 := by
    rw [← D'.source_congruence]
    exact Subgroup.mem_map.mpr ⟨z.val, hz', hg₁'.symm⟩
  let u : B.rootBlockSubgroup x r a.1 := ⟨g, hg⟩
  refine (show ∃ u' : B'.rootBlockSubgroup (B.apartmentComparison B' e θ he x) r
      (B.compareIndivisibleRoot B' e θ he a).1, (u' : rationalPoints H) = g' from
        ⟨⟨g', hg'⟩, rfl⟩).elim fun u' hu' => ?_
  have hnn : D.n ≤ D.n + D.n := by
    rw [← PNat.coe_le_coe, PNat.add_coe]; exact Nat.le_add_right _ _
  have hmm : ((D.n + D.n : ℕ+) : ℕ) ≤ 2 * (D.n : ℕ) := by rw [PNat.add_coe, two_mul]
  refine (Submodule.Quotient.mk_surjective _
    (Multiplicative.toAdd (D.source.congruenceLieHom D.source_smooth hnn hmm z))).elim
      fun Z hZ => ?_
  have hZc : D.source.congruenceLieHom D.source_smooth hnn hmm z =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z) :=
    Multiplicative.toAdd.injective hZ.symm
  have hZm : Z.val ∈ D'.source.lieLatticeAt D'.n := by
    rw [hsrc, hn]
    exact Z.2
  have hZ₀ := D.hom_eq_mk_of_congruenceLieHom hnn hmm z Z hZc
  have hA : GenericLie.map O j Z.val ∈ B.moyPrasadRootBlockLie hT x a r := by
    rw [← hL]
    exact Submodule.mem_map_of_mem Z.2
  have hA' : GenericLie.map O (j ≫ θ.hom) Z.val ∈ B'.moyPrasadRootBlockLie hT'
      (B.apartmentComparison B' e θ he x) (B.compareIndivisibleRoot B' e θ he a) r := by
    rw [← hL']
    exact Submodule.mem_map_of_mem hZm
  let A : (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup := ⟨GenericLie.map O j Z.val, hA⟩
  refine (show ∃ A' : (B'.moyPrasadRootBlockLie hT' (B.apartmentComparison B' e θ he x)
      (B.compareIndivisibleRoot B' e θ he a) r).toAddSubgroup,
      A'.val = GenericLie.map O (j ≫ θ.hom) Z.val from ⟨⟨_, hA'⟩, rfl⟩).elim fun A' hA'v => ?_
  refine (show ∃ Y : (B'.moyPrasadDepthLie hT' (B.apartmentComparison B' e θ he x)
      r).toAddSubgroup, Y.val = A'.val from ⟨⟨A'.val, A'.2.1⟩, rfl⟩).elim fun Y hY => ?_
  let X : (B.moyPrasadDepthLie hT x r).toAddSubgroup := ⟨A.val, A.2.1⟩
  have h₁ := hcomm z u hzg.symm ⟨Z.val, Z.2⟩ A rfl hZ₀
  have h₂ := root_value_of_congruenceData D' hcomm' hsrc hn D.source_smooth hnn hmm z Z hZc
    u' (hu'.trans hg₁') A' hA'v
  refine ⟨X, Y, ?_, hinc u g rfl A X rfl h₁, hinc' u' g' hu'.symm A' Y hY h₂⟩
  rw [hY, hA'v]
  exact GenericLie.map_comp O j θ.hom Z.val

/-- The doubled transported root is a root when the doubled root is. -/
theorem two_nsmul_compareIndivisibleRoot_mem (e : B.S ≅ B'.S) (θ : H ≅ H)
    (he : B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i) (a : B.IndivisibleRoot)
    (h2a : 2 • a.1.val ∈ relativeRoots B.i) :
    2 • (B.compareIndivisibleRoot B' e θ he a).1.val ∈ relativeRoots B'.i := by
  change 2 • characterLattice.congr e a.1.val ∈ relativeRoots B'.i
  rw [← map_nsmul]
  exact (roots_mem_of_transport_iff e θ he (2 • a.1.val)).mpr h2a

set_option maxHeartbeats 800000 in
/-- The transported chart sends a unitary parameter to the image under the ambient
isomorphism of the point that the original chart gives it. -/
theorem map_compare_parameterPoint {θ : H ≅ H} (e : B.S ≅ B'.S)
    (he : B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i) (a : B.IndivisibleRoot)
    (Q : ValuedUnitaryHeisenbergCoordinates B a.1) (hQ : Q.IsMoyPrasadChart)
    (p : SU3Root.rationalParameters Q.coords.base Q.coords.extension) :
    rationalPoints.map (Q.compare e θ he hQ).coords.inclusion
        ((Q.compare e θ he hQ).parameterPoint p) =
      rationalPoints.map θ.hom (rationalPoints.map Q.coords.inclusion (Q.parameterPoint p)) := by
  rw [← rationalPoints.map_comp_apply]
  rfl

set_option maxHeartbeats 800000 in
/-- The same unitary parameter in the transported chart gives compatible
representatives on a multipliable root block. -/
theorem IsMoyPrasadProductHom.root_representatives_of_unitaryChart
    {θ : H ≅ H} (e : B.S ≅ B'.S)
    (he : B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)
    {x : B.Apartment}
    {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT')}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    {φ' : B'.UnramifiedMoyPrasadHom hT' (B.apartmentComparison B' e θ he x) r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hφ' : B'.IsMoyPrasadProductHom hT' (B.apartmentComparison B' e θ he x) hr hrs hs hWeak' φ')
    (a : B.IndivisibleRoot) (h2a : 2 • a.1.val ∈ relativeRoots B.i)
    (Q : ValuedUnitaryHeisenbergCoordinates B a.1) (hQ : Q.IsMoyPrasadChart)
    (g : B.minimalCongruentMoyPrasad hT x r)
    (g' : B'.minimalCongruentMoyPrasad hT' (B.apartmentComparison B' e θ he x) r)
    (hgg' : (g' : rationalPoints H) = rationalPoints.map θ.hom g)
    (hg : (g : rationalPoints H) ∈ B.rootBlockSubgroup x r a.1) :
    ∃ (X : (B.moyPrasadDepthLie hT x r).toAddSubgroup)
      (Y : (B'.moyPrasadDepthLie hT' (B.apartmentComparison B' e θ he x) r).toAddSubgroup),
      Y.val = GenericLie.map O θ.hom X.val ∧
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
      φ' g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  have hQ' := Q.isMoyPrasadChart_compare e θ he hQ
  have h2a' : 2 • (B.compareIndivisibleRoot B' e θ he a).1.val ∈ relativeRoots B'.i :=
    two_nsmul_compareIndivisibleRoot_mem e θ he a h2a
  refine (hφ.2 a).elim fun ρ hobt11 => ?_
  have hρ := hobt11.1
  have hinc := hobt11.2
  refine (hφ'.2 (B.compareIndivisibleRoot B' e θ he a)).elim fun ρ' hobt12 => ?_
  have hρ' := hobt12.1
  have hinc' := hobt12.2
  have hgR : (g : rationalPoints H) ∈ rootGroupPoints B.i a.1 :=
    ((Subgroup.closure_le _).mpr (B.apartment.filtrationBlock_subset_rootGroupPoints x
      (fun _ => (r : ℝ)) a.1)) hg
  let w : rationalPoints Q.coords.weilGroup :=
    (Q.coords.isRootSubgroup.pointsEquiv (Over.mk (𝟙 _))).symm ⟨g, hgR⟩
  let p := Q.coords.pointsEquiv w
  have hgp : (g : rationalPoints H) =
      rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) := by
    change (g : rationalPoints H) =
      rationalPoints.map Q.coords.inclusion (Q.coords.pointsEquiv.symm (Q.coords.pointsEquiv w))
    rw [MulEquiv.symm_apply_apply]
    exact (Q.coords.isRootSubgroup.pointsEquiv_symm_comp
      (⟨g, hgR⟩ : rootGroupPoints B.i a.1)).symm
  have hgp' : (g' : rationalPoints H) =
      rationalPoints.map (Q.compare e θ he hQ).coords.inclusion
        ((Q.compare e θ he hQ).parameterPoint p) := by
    rw [map_compare_parameterPoint e he a Q hQ p, ← hgp]
    exact hgg'
  have hg' : (g' : rationalPoints H) ∈ B'.rootBlockSubgroup (B.apartmentComparison B' e θ he x) r
      (B.compareIndivisibleRoot B' e θ he a).1 := by
    rw [hgg', ← B.map_rootBlockSubgroup_comparison B' e θ he x a r]
    exact Subgroup.mem_map_of_mem _ hg
  let u : B.rootBlockSubgroup x r a.1 := ⟨g, hg⟩
  refine (show ∃ u' : B'.rootBlockSubgroup (B.apartmentComparison B' e θ he x) r
      (B.compareIndivisibleRoot B' e θ he a).1, (u' : rationalPoints H) = g' from
        ⟨⟨g', hg'⟩, rfl⟩).elim fun u' hu' => ?_
  refine (hρ.2 h2a Q hQ p u hgp).elim fun A hobt14 => ?_
  have hA := hobt14.1
  have hρu := hobt14.2
  refine (hρ'.2 h2a' (Q.compare e θ he hQ) hQ' p u' (hu'.trans hgp')).elim fun A' hobt15 => ?_
  have hA' := hobt15.1
  have hρu' := hobt15.2
  refine (show ∃ Y : (B'.moyPrasadDepthLie hT' (B.apartmentComparison B' e θ he x)
      r).toAddSubgroup, Y.val = A'.val from ⟨⟨A'.val, A'.2.1⟩, rfl⟩).elim fun Y hY => ?_
  let X : (B.moyPrasadDepthLie hT x r).toAddSubgroup := ⟨A.val, A.2.1⟩
  refine ⟨X, Y, ?_, hinc u g rfl A X rfl hρu, hinc' u' g' hu'.symm A' Y hY hρu'⟩
  rw [hY]
  change A'.val = GenericLie.map O θ.hom A.val
  rw [hA, hA']
  exact Q.moyPrasadLieValue_compare e θ he hQ p

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- To prove the product square it suffices to find compatible representatives on
the torus image and on every indivisible root block. -/
theorem commutes_of_product_representatives
    {x : B.Apartment} {x' : B'.Apartment} {r s : ℝ≥0}
    {φ : B.UnramifiedMoyPrasadHom hT x r s} {φ' : B'.UnramifiedMoyPrasadHom hT' x' r s}
    {f : rationalPoints H →* rationalPoints H} {d : GenericLie O H →+ GenericLie O H}
    (hJ : ∀ g ∈ B.minimalCongruentMoyPrasad hT x r, f g ∈ B'.minimalCongruentMoyPrasad hT' x' r)
    (hL : ∀ v ∈ ({r, s} : Set ℝ≥0), ∀ X ∈ B.moyPrasadDepthLie hT x v,
      d X ∈ B'.moyPrasadDepthLie hT' x' v)
    (htorus : ∀ (g : B.minimalCongruentMoyPrasad hT x r),
      (g : rationalPoints H) ∈ (B.minimalCongruentTorusFiltration hT r).map
        (rationalPoints.map B.centralizer.j) →
      ∃ (X : (B.moyPrasadDepthLie hT x r).toAddSubgroup)
        (Y : (B'.moyPrasadDepthLie hT' x' r).toAddSubgroup),
        Y.val = d X.val ∧ φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
        φ' ⟨f g, hJ g g.2⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk Y))
    (hroot : ∀ (a : B.IndivisibleRoot) (g : B.minimalCongruentMoyPrasad hT x r),
      (g : rationalPoints H) ∈ B.rootBlockSubgroup x r a.1 →
      ∃ (X : (B.moyPrasadDepthLie hT x r).toAddSubgroup)
        (Y : (B'.moyPrasadDepthLie hT' x' r).toAddSubgroup),
        Y.val = d X.val ∧ φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
        φ' ⟨f g, hJ g g.2⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk Y)) :
    MoyPrasadHom.Commutes f d φ φ' := by
  have hrL := hL r (Set.mem_insert _ _)
  have hsL := hL s (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply (MoyPrasadHom.commutes_iff_comp_eq hJ hrL hsL).mpr
  have hval (g : B.minimalCongruentMoyPrasad hT x r)
      (X : (B.moyPrasadDepthLie hT x r).toAddSubgroup)
      (Y : (B'.moyPrasadDepthLie hT' x' r).toAddSubgroup)
      (hY : Y.val = d X.val) (hX : φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X))
      (hφ' : φ' ⟨f g, hJ g g.2⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk Y)) :
      (φ'.comp (MoyPrasadHom.mapPoints hJ)) g =
        ((MoyPrasadHom.mapLieQuotient hrL hsL).toMultiplicative.comp φ) g := by
    have hY' : Y = ⟨d X, hrL X X.2⟩ := Subtype.ext hY
    change φ' ⟨f g, hJ g g.2⟩ = (MoyPrasadHom.mapLieQuotient hrL hsL).toMultiplicative (φ g)
    calc φ' ⟨f g, hJ g g.2⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := hφ'
      _ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d X, hrL X X.2⟩) := by rw [hY']
      _ = (MoyPrasadHom.mapLieQuotient hrL hsL).toMultiplicative
            (Multiplicative.ofAdd (QuotientAddGroup.mk X)) := rfl
      _ = (MoyPrasadHom.mapLieQuotient hrL hsL).toMultiplicative (φ g) :=
            (congrArg (MoyPrasadHom.mapLieQuotient hrL hsL).toMultiplicative hX).symm
  refine B.minimalCongruentMoyPrasad_hom_ext hT (fun g hg => ?_) (fun a g hg => ?_)
  · obtain ⟨X, Y, hY, hX, hφ'⟩ := htorus g hg
    exact hval g X Y hY hX hφ'
  · obtain ⟨X, Y, hY, hX, hφ'⟩ := hroot a g hg
    exact hval g X Y hY hX hφ'

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- Matched-torus equivariance from congruence models and valued unitary charts. -/
theorem IsMoyPrasadProductHom.commutes_of_matchingTori_of_rootModels
    {θ : H ≅ H} (e : B.S ≅ B'.S)
    (he : B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)
    {x : B.Apartment} {x' : B'.Apartment} (hθ : B.AutomorphismMapsPoint B' θ x x')
    {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT')}
    {φ : B.UnramifiedMoyPrasadHom hT x r s} {φ' : B'.UnramifiedMoyPrasadHom hT' x' r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hφ' : B'.IsMoyPrasadProductHom hT' x' hr hrs hs hWeak' φ')
    (hModels : ∀ a : B.IndivisibleRoot,
      (∃ (U : GroupScheme (Spec (CommRingCat.of K))) (_ : IsAffineHom U.X.hom) (j : U ⟶ H),
        (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j ∧
          Nonempty (B.MoyPrasadRootCongruenceData x a r s j)) ∨
      (2 • a.1.val ∈ relativeRoots B.i ∧
        ∃ Q : ValuedUnitaryHeisenbergCoordinates B a.1, Q.IsMoyPrasadChart)) :
    MoyPrasadHom.Commutes (rationalPoints.map θ.hom) (GenericLie.map O θ.hom).toAddMonoidHom
      φ φ' := by
  have hx := B.apartmentComparison_eq_of_automorphismMapsPoint B' e he hθ
  subst x'
  have hJ (g) (hg : g ∈ B.minimalCongruentMoyPrasad hT x r) :
      rationalPoints.map θ.hom g ∈ B'.minimalCongruentMoyPrasad hT'
        (B.apartmentComparison B' e θ he x) r := by
    rw [← B.map_minimalCongruentMoyPrasad_of_mapsPoint B' hT hT' hθ]
    exact Subgroup.mem_map_of_mem _ hg
  refine commutes_of_product_representatives hJ ?_ (fun g hg => ?_) (fun a g hg => ?_)
  · intro v _ X hX
    change GenericLie.map O θ.hom X ∈ B'.moyPrasadDepthLie hT'
      (B.apartmentComparison B' e θ he x) v
    rw [← B.map_moyPrasadDepthLie_of_mapsPoint B' hT hT' hθ]
    exact Submodule.mem_map_of_mem hX
  · exact hφ.torus_representatives e he hφ' g ⟨_, hJ g g.2⟩ rfl hg
  · rcases hModels a with ⟨U, _, j, hj, ⟨D⟩⟩ | ⟨h2a, Q, hQ⟩
    · exact hφ.root_representatives_of_congruenceData e he hφ' a hj D g ⟨_, hJ g g.2⟩ rfl hg
    · exact hφ.root_representatives_of_unitaryChart e he hφ' a h2a Q hQ g ⟨_, hJ g g.2⟩ rfl hg

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
