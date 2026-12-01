import Langlands.Geometry.Building.TorusFiltration.KernelImageProof
import Langlands.Geometry.Building.TorusFiltration.LieFiltrationProof
import Langlands.Geometry.Building.TorusFiltration.ResiduePowerProof
import Langlands.GroupScheme.AffineNormalSubgroupQuotientProof
import Langlands.GroupScheme.CentralIsogeny.CenterTangentQuotient
import Langlands.GroupScheme.Commutative.MultiplicativePartQuotient
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.IntegralModel.GenericCommutativity
import Langlands.GroupScheme.IntegralModel.LieLatticeReductionCokernel
import Langlands.GroupScheme.IntegralModel.PointReductionCokernel
import Langlands.GroupScheme.Lie.SchematicImage
import Langlands.GroupScheme.Rational.VectorPointLieNaturality
import Langlands.GroupScheme.Torus.WeylGroupSchemeQuotientPoints
import Langlands.GroupScheme.Unipotent.PerfectExponentVectorProof

/-! # The positive-depth quotient isomorphism for minimal congruent tori -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal Pointwise ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Geometry.Building

attribute [local instance high] GenericLie.instIsScalarTower

private theorem cokernel_rationalPoints_ker {k : Type u} [Field k]
    {H G Q : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] (f : H ⟶ G) (q : G ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (SchematicImage.inclusion f)) q)
    (hproj : Function.Surjective (rationalPoints.map (SchematicImage.projection f))) :
    (rationalPoints.map q).ker = (rationalPoints.map f).range := by
  have hcomp (y : rationalPoints H) :
      rationalPoints.map (SchematicImage.inclusion f)
        (rationalPoints.map (SchematicImage.projection f) y) = rationalPoints.map f y := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      SchematicImage.projection_inclusion]
  ext x
  change (x ≫ q.hom.hom = 1) ↔ ∃ y : rationalPoints H, rationalPoints.map f y = x
  rw [← mem_range_kernelι_iff, hq.2.2.2, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hproj z
    exact ⟨y, (hcomp y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨rationalPoints.map (SchematicImage.projection f) y, hcomp y⟩

private theorem cokernel_lie_ker {R k : Type u} [CommRing R] [Field k] [Algebra R k]
    {H G Q : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [IsAffineHom Q.X.hom]
    [Smooth H.X.hom] [ConnectedSpace H.X.left] [LocallyOfFiniteType G.X.hom]
    (f : H ⟶ G) (q : G ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (SchematicImage.inclusion f)) q)
    (hker : Smooth (GroupScheme.kernel f).X.hom) :
    LinearMap.ker (GenericLie.map R q) = LinearMap.range (GenericLie.map R f) := by
  let i := SchematicImage.inclusion f
  let : IsAffineHom (SchematicImage.image f).X.hom := SchematicImage.instSchematicImage10 f
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  have he : LinearMap.ker (Lie.targetMapLinear q k) =
      LinearMap.range (Lie.targetMapLinear f k) := by
    rw [← lie_range_kernelι_eq_ker_targetMapLinear, hq.2.2.2,
      SubgroupFunctor.lie_eq_range _ _ i ⟨inferInstance, rfl⟩]
    exact Lie.range_schematicImage_inclusion_of_smooth_kernel f hker k
  ext X
  change X ∈ LinearMap.ker (Lie.targetMapLinear q k) ↔
    X ∈ LinearMap.range (Lie.targetMapLinear f k)
  rw [he]

private theorem pow_eq_one_on_all_tests {k : Type u} [Field k] [IsAlgClosed k]
    (Q : GroupScheme (Spec (CommRingCat.of k))) [Smooth Q.X.hom] [IsAffineHom Q.X.hom]
    (p : ℕ) (hp : ∀ x : rationalPoints Q, x ^ p = 1) :
    ∀ (U : Over (Spec (CommRingCat.of k))) (x : U ⟶ Q.X), x ^ p = 1 := by
  let : IsReduced Q.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ Q.X.hom
  have he : (𝟙 Q.X) ^ p = (1 : Q.X ⟶ Q.X) := by
    apply hom_ext_rationalPoints
    intro x
    rw [MonObj.comp_pow, Category.comp_id, MonObj.comp_one]
    exact hp x
  intro U x
  calc
    x ^ p = x ≫ (𝟙 Q.X) ^ p := by rw [MonObj.comp_pow, Category.comp_id]
    _ = 1 := by rw [he, MonObj.comp_one]

private theorem pointLieEquivOfExponent {R k : Type u} [CommRing R] [Field k] [Algebra R k]
    [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Q : GroupScheme (Spec (CommRingCat.of k))) [Smooth Q.X.hom] [IsAffineHom Q.X.hom]
    [IsCommMonObj Q.X] (hConnected : ConnectedSpace Q.X.left)
    (hPower : ∀ x : rationalPoints Q, x ^ p = 1) :
    Nonempty (Additive (rationalPoints Q) ≃+ GenericLie R Q) := by
  obtain ⟨n, ⟨e⟩⟩ := perfectFieldExponentVectorGroup k p Q hConnected
    (pow_eq_one_on_all_tests Q p hPower)
  let coord := RelativeRoot.vectorCoordinatesAlongIso
    (VectorGroup.coordinates (CommRingCat.of k) n) e
  have hcoord : RelativeRoot.IsNaturalVectorCoordinates coord :=
    (VectorGroup.isNaturalVectorCoordinates (k := k) (n := n)).alongIso _ e
  exact ⟨((GaloisPointComparison.rationalCoeffEquiv k Q).toAdditive.trans
    (RelativeRoot.vectorPointLieEquiv coord hcoord (CommAlgCat.of k k))).trans
    (GenericLie.equiv R Q).symm.toAddEquiv⟩

section IntegralModels

variable {R K : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "κ" => IsLocalRing.ResidueField R

private theorem integralModelQuotientIso
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsCommMonObj G.X]
    {M N : IntegralModel R K G} (φ : N.Hom M (𝟙 G))
    (hN : N.IsSmooth) (hM : M.IsSmooth) [IsAlgClosed κ]
    [ConnectedSpace M.specialFibre.X.left] [ConnectedSpace N.specialFibre.X.left]
    (hC : M.congruenceSubgroup ≤ N.integralPoints)
    (hL : IsLocalRing.maximalIdeal R • M.lieLattice ≤ N.lieLattice)
    (hker : Smooth (GroupScheme.kernel φ.specialFibreMap).X.hom)
    (p : ℕ) [Fact p.Prime] [CharP κ p]
    (hPower : ∀ y : M.integralPoints, y.val ^ p ∈ N.integralPoints) :
    Nonempty ((M.integralPoints ⧸ N.integralPoints.subgroupOf M.integralPoints) ≃*
      Multiplicative (M.lieLattice ⧸ N.lieLattice.comap M.lieLattice.subtype)) := by
  classical
  let f := φ.specialFibreMap
  let i := SchematicImage.inclusion f
  let : Smooth M.group.X.hom := hM
  let : Smooth N.group.X.hom := hN
  let : Smooth M.specialFibre.X.hom := by
    change Smooth (pullback.snd M.group.X.hom (IntegralModel.residueBaseMap R))
    infer_instance
  let : Smooth N.specialFibre.X.hom := by
    change Smooth (pullback.snd N.group.X.hom (IntegralModel.residueBaseMap R))
    infer_instance
  let : IsCommMonObj M.group.X := M.isCommMonObj_group
  let : IsCommMonObj M.specialFibre.X :=
    Functor.isCommMonObj_obj (F := Over.pullback (IntegralModel.residueBaseMap R))
      (M := M.group.X)
  have hi : IsClosedSubgroup i := inferInstanceAs (IsClosedImmersion i.hom.hom.left)
  have hpFppf := SchematicImage.isFppfQuotient_projection f
  let : Smooth (SchematicImage.image f).X.hom := hpFppf.smooth_target
  obtain ⟨Q, q, _, hQAffine, hq⟩ := affineNormalSubgroupQuotient κ M.specialFibre
    (SchematicImage.image f) i hi (MultiplicativePart.isNormal_of_isCommMonObj _)
  let : IsAffineHom Q.X.hom := hQAffine
  let : Smooth Q.X.hom := hq.smooth_target
  let : Flat q.hom.hom.left := hq.1
  let : Surjective q.hom.hom.left := hq.2.1
  let : QuasiCompact (q.hom.hom.left ≫ Q.X.hom) := by
    rw [Over.w q.hom.hom]
    infer_instance
  let : QuasiCompact q.hom.hom.left := QuasiCompact.of_comp q.hom.hom.left Q.X.hom
  let : IsCommMonObj Q.X := isCommMonObj_of_fpqc q
  have hQConnected : ConnectedSpace Q.X.left :=
    q.hom.hom.left.surjective.connectedSpace q.hom.hom.left.continuous
  have hqPoints := rationalPoints.map_surjective_of_surjective q hq.2.1
  have hqPointsKer := cokernel_rationalPoints_ker f q hq
    (rationalPoints.map_surjective_of_surjective _ hpFppf.2.1)
  let points := IntegralModel.pointQuotientEquivSpecialFibreCokernel
    φ q hN hM hC hqPoints hqPointsKer
  have hQPower (x : rationalPoints Q) : x ^ p = 1 := by
    obtain ⟨z, rfl⟩ := points.surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    rw [← map_pow, ← QuotientGroup.mk_pow]
    rw [(QuotientGroup.eq_one_iff (y ^ p)).2 (hPower y), map_one]
  obtain ⟨pointLie⟩ := pointLieEquivOfExponent (R := R) p Q hQConnected hQPower
  have hqSmooth : Smooth q.hom.hom.left := hq.smooth_of_smooth_kernel
    (⟨Over.mono_of_mono_left _, rfl⟩ : (SubgroupFunctor.range i).IsRepresentedBy i)
    inferInstance
  have hqLie : Function.Surjective (GenericLie.map R q) :=
    Lie.targetMapLinear_surjective_of_smooth q κ hqSmooth
  let lattices : (M.lieLattice ⧸ N.lieLattice.comap M.lieLattice.subtype) ≃ₗ[R] GenericLie R Q :=
    (IntegralModel.lieLatticeQuotientEquivSpecialFibreCokernel φ hN hM hL).trans
      ((Submodule.quotEquivOfEq _ _ (cokernel_lie_ker f q hq hker).symm).trans
        ((GenericLie.map R q).quotKerEquivOfSurjective hqLie))
  exact ⟨(points.toAdditive.trans (pointLie.trans lattices.symm.toAddEquiv)).toMultiplicative⟩

end IntegralModels

private def pointQuotientCongr {G : Type u} [Group G] [IsMulCommutative G]
    {A B A' B' : Subgroup G} (hA : A = A') (hB : B = B') :
    (A ⧸ B.subgroupOf A) ≃* (A' ⧸ B'.subgroupOf A') := by
  subst A'
  subst B'
  exact MulEquiv.refl _

/-- The corrected torus quotient comparison of KP Proposition B.10.17 over the maximal
unramified extension, using the points and the Lie algebra of the same residue quotient. -/
theorem minimalCongruentQuotientIso : MinimalCongruentQuotientIsoStatement.{u} := by
  classical
  intro F _ _ _ _ T _ hT r s hr hrs hs₁ hs₂
  let O := fixedFieldIntegers F
  let κ := IsLocalRing.ResidueField O
  let p := ringChar κ
  let : HenselianLocalRing O := (fixedFieldIntegers_strictHenselian F).2.1
  let : IsAlgClosed κ := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  let : Fact p.Prime := ⟨by
    let : Algebra 𝓀[F] κ := (residueToFixedField F).toAlgebra
    rw [show p = ringChar 𝓀[F] from (Algebra.ringChar_eq 𝓀[F] κ).symm]
    exact CharP.prime_ringChar 𝓀[F]⟩
  let : CharP κ p := ringChar.charP κ
  let : IsCommMonObj T.toGrp.X := T.comm
  let M := (minimalCongruentModel F T hT r).val
  let N := (minimalCongruentModel F T hT s).val
  let φ : N.Hom M (𝟙 T.toGrp) := minimalCongruentModelHom F T hT hrs.le
  have hM : M.IsSmooth := (minimalCongruentModel F T hT r).property.1
  have hN : N.IsSmooth := (minimalCongruentModel F T hT s).property.1
  let : ConnectedSpace M.specialFibre.X.left :=
    M.hasConnectedSpecialFibre_of_geometricallyConnected
      (M.hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
        (minimalCongruentModel F T hT r).property.2.1)
  let : ConnectedSpace N.specialFibre.X.left :=
    N.hasConnectedSpecialFibre_of_geometricallyConnected
      (N.hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
        (minimalCongruentModel F T hT s).property.2.1)
  have hPr : M.integralPoints = minimalCongruentPoints F T hT r :=
    (minimalCongruentModel F T hT r).property.2.2
  have hPs : N.integralPoints = minimalCongruentPoints F T hT s :=
    (minimalCongruentModel F T hT s).property.2.2
  have hC : M.congruenceSubgroup ≤ N.integralPoints := by
    rw [minimalCongruentCongruence F T hT r M hM hPr, hPs]
    exact minimalCongruentPoints_antitone F T hT hs₁
  have hL : IsLocalRing.maximalIdeal O • M.lieLattice ≤ N.lieLattice := by
    change IsLocalRing.maximalIdeal O • minimalCongruentLie F T hT r ≤
      minimalCongruentLie F T hT s
    rw [(minimalCongruentLieFiltration F T hT).2.2 r]
    exact minimalCongruentLie_antitone F T hT hs₁
  have hker : Smooth (GroupScheme.kernel φ.specialFibreMap).X.hom :=
    (minimalCongruentKernelImage F T hT r s hrs).1
  have hPower (y : M.integralPoints) : y.val ^ p ∈ N.integralPoints := by
    have hy : y.val ∈ minimalCongruentPoints F T hT r := by
      rw [← hPr]
      exact y.property
    rw [hPs]
    exact minimalCongruentResiduePower F T hT r s hr hrs.le hs₂ hs₁ y.val hy
  obtain ⟨e⟩ := integralModelQuotientIso φ hN hM hC hL hker p hPower
  exact ⟨(pointQuotientCongr hPr.symm hPs.symm).trans e⟩

end Langlands.Geometry.Building
