import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof
import Langlands.Geometry.Building.TorusFiltration.MoyPrasad
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadGaloisDescentModels
import Langlands.Geometry.Building.TorusFiltration.ResiduePowerStatement
import Langlands.Geometry.FormalGroup.CompletedUnramifiedFrobenius
import Langlands.GroupScheme.Absolute.SolvableSemisimpleCentralizer.DerivedStages
import Langlands.GroupScheme.AffineCokernelGeometricComparison
import Langlands.GroupScheme.IntegralModel.CokernelGalois

/-! # Galois equivariance of the shallow torus Moy–Prasad comparison -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.BruhatTits.IntegralModels Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal Pointwise ValuativeRel

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

namespace Langlands.Geometry.Building

open GaloisPointComparison

private theorem smoothModelSpecialFibre {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G) (hM : M.IsSmooth) :
    Smooth M.specialFibre.X.hom := by
  let : Smooth M.group.X.hom := hM
  change Smooth (pullback.snd M.group.X.hom (residueBaseMap R))
  infer_instance

private theorem commutativeModelSpecialFibre {R K : Type u} [CommRing R] [IsDomain R]
    [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsCommMonObj G.X]
    (M : IntegralModel R K G) (hM : M.IsSmooth) : IsCommMonObj M.specialFibre.X := by
  let : Smooth M.specialFibre.X.hom := smoothModelSpecialFibre M hM
  apply SemisimpleCentralizer.isCommMonObj_of_commuting_points
  intro x y
  obtain ⟨s, rfl⟩ := M.reduction_surjective hM x
  obtain ⟨t, rfl⟩ := M.reduction_surjective hM y
  have h : s * t = t * s := M.integralPointMap_injective (by
    rw [map_mul, map_mul]
    exact mul_comm _ _)
  rw [← map_mul, ← map_mul, h]

section Depth

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffine T.X.left] (hT : IsTorus T.toGrp)

private local instance shallowDepthIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance shallowDepthIntegerLocalHom :
    IsLocalHom (algebraMap ↥𝒪[F] (fixedFieldIntegers F)) :=
  integerToFixedField_isLocalHom F

private local instance shallowDepthDVR : IsDiscreteValuationRing (fixedFieldIntegers F) :=
  (fixedFieldIntegers_strictHenselian F).1

/-- The first congruence subgroup of a smooth model at depth `r` lies in the
integral points of a model at any depth at most `r + 1`. -/
private theorem congruenceSubgroup_le_of_depth {r s : ℝ≥0} (hs : s ≤ r + 1)
    {P Q : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) T.toGrp} (hP : P.IsSmooth)
    (hp : P.integralPoints = minimalCongruentPoints F T hT r)
    (hq : Q.integralPoints = minimalCongruentPoints F T hT s) :
    P.congruenceSubgroup ≤ Q.integralPoints :=
  (minimalCongruentCongruence F T hT r P hP hp).le.trans
    ((minimalCongruentPoints_antitone F T hT hs).trans hq.ge)

/-- The maximal ideal sends the Lie lattice at depth `r` into the Lie lattice
at any depth at most `r + 1`. -/
private theorem maximalIdeal_smul_lieLattice_le_of_depth
    (hLattice : CongruenceModelLieLatticeStatement.{u}) {r s : ℝ≥0} (hs : s ≤ r + 1)
    {P Q : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) T.toGrp}
    (hP : P.IsSmooth) (hQ : Q.IsSmooth)
    (hp : P.integralPoints = minimalCongruentPoints F T hT r)
    (hq : Q.integralPoints = minimalCongruentPoints F T hT s) :
    IsLocalRing.maximalIdeal (fixedFieldIntegers F) • P.lieLattice ≤ Q.lieLattice := by
  have hh := smul_lieLattice_eq_minimalCongruentLie F T hT hLattice r 1 hP hp
  have he : IsLocalRing.maximalIdeal (fixedFieldIntegers F) • P.lieLattice =
      minimalCongruentLie F T hT (r + 1) := by
    simpa only [pow_one, Nat.cast_one] using hh
  exact he.le.trans ((minimalCongruentLie_antitone F T hT hs).trans
    (lieLattice_eq_minimalCongruentLie F T hT s hQ hq).ge)

/-- In the shallow range the power by the residue characteristic sends depth
`r` into depth `s`. -/
private theorem pow_ringChar_mem_of_depth
    (hPower : MinimalCongruentResiduePowerStatement.{u}) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (h₂r : s ≤ 2 * r) (hs : s ≤ r + 1)
    {P Q : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) T.toGrp}
    (hp : P.integralPoints = minimalCongruentPoints F T hT r)
    (hq : Q.integralPoints = minimalCongruentPoints F T hT s) (g : P.integralPoints) :
    g.val ^ ringChar (IsLocalRing.ResidueField ↥𝒪[F]) ∈ Q.integralPoints := by
  apply hq.ge
  rw [Algebra.ringChar_eq (IsLocalRing.ResidueField ↥𝒪[F])
    (IsLocalRing.ResidueField (fixedFieldIntegers F))]
  exact hPower F T hT r s hr hrs h₂r hs g.val (hp.le g.property)

end Depth

section Torus

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "T" => torusUnramifiedBaseChange F S

private local instance shallowGaloisIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance shallowGaloisIntegerScalarTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance shallowGaloisIntegerLocalHom :
    IsLocalHom (algebraMap ↥𝒪[F] (fixedFieldIntegers F)) :=
  integerToFixedField_isLocalHom F

private local instance shallowGaloisHenselian : HenselianLocalRing O :=
  (fixedFieldIntegers_strictHenselian F).2.1

private local instance shallowGaloisResidueIsAlgClosed :
    IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
  (fixedFieldResidueIsAlgClosure F).isAlgClosed

private theorem coefficientAction_commutes (σ : K ≃ₐ[F] K) :
    (algebraMap O K).comp (fixedFieldIntegerAlgAut F σ).toRingHom =
      σ.toRingHom.comp (algebraMap O K) :=
  RingHom.ext (fun x =>
    Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut_coe F σ x)

private local instance shallowTorusBaseAffine : IsAffineHom S.toGrp.X.hom :=
  isAffineHom_of_isAffine _

private local instance shallowTorusGenericAffine : IsAffineHom (T).toGrp.X.hom :=
  isAffineHom_of_isAffine _

private local instance shallowTorusGenericComm :
    IsCommMonObj (baseChanged F (inertiaFixedField F) S.toGrp).X := (T).comm

set_option maxHeartbeats 400000 in
omit [IsAffine (torusUnramifiedBaseChange F S).X.left] in
/-- The abstract coefficient-equivariance theorem for the two descended
models of a torus over the integers of the base field. -/
private theorem torusModelPointLieGalois_of_cokernel
    (M N : IntegralModel ↥𝒪[F] F S.toGrp)
    (Q₀ : GroupScheme (Spec (CommRingCat.of (IsLocalRing.ResidueField ↥𝒪[F]))))
    [IsAffineHom Q₀.X.hom] [Smooth Q₀.X.hom] [IsCommMonObj Q₀.X] [ConnectedSpace Q₀.X.left]
    (q₀ : M.specialFibre ⟶ Q₀)
    (f : (N.baseChange O K).Hom (M.baseChange O K) (𝟙 (baseChanged F K S.toGrp)))
    (hM : (M.baseChange O K).IsSmooth) (hN : (N.baseChange O K).IsSmooth)
    (hC : (M.baseChange O K).congruenceSubgroup ≤ (N.baseChange O K).integralPoints)
    (hL : IsLocalRing.maximalIdeal O • (M.baseChange O K).lieLattice ≤
      (N.baseChange O K).lieLattice)
    (hExp : ∀ g : (M.baseChange O K).integralPoints,
      g.val ^ ringChar (IsLocalRing.ResidueField ↥𝒪[F]) ∈ (N.baseChange O K).integralPoints)
    (hqP : Function.Surjective (rationalPoints.map
      ((M.specialFibreBaseChangeIso O K).inv ≫
        (GroupScheme.baseChange (baseMap (IsLocalRing.ResidueField ↥𝒪[F])
          (IsLocalRing.ResidueField O))).map q₀)))
    (hkP : (rationalPoints.map
      ((M.specialFibreBaseChangeIso O K).inv ≫
        (GroupScheme.baseChange (baseMap (IsLocalRing.ResidueField ↥𝒪[F])
          (IsLocalRing.ResidueField O))).map q₀)).ker =
        (rationalPoints.map f.specialFibreMap).range)
    (hqL : Function.Surjective (GenericLie.map O
      ((M.specialFibreBaseChangeIso O K).inv ≫
        (GroupScheme.baseChange (baseMap (IsLocalRing.ResidueField ↥𝒪[F])
          (IsLocalRing.ResidueField O))).map q₀)))
    (hkL : LinearMap.ker (GenericLie.map O
      ((M.specialFibreBaseChangeIso O K).inv ≫
        (GroupScheme.baseChange (baseMap (IsLocalRing.ResidueField ↥𝒪[F])
          (IsLocalRing.ResidueField O))).map q₀)) =
        LinearMap.range (GenericLie.map O f.specialFibreMap)) :
    PointLieQuotientGalois (fun σ g => rationalConjugate F K S.toGrp σ g)
      (modelGenericLieConjugate (G := S.toGrp) O K)
      (M.baseChange O K).integralPoints (N.baseChange O K).integralPoints
      (M.baseChange O K).lieLattice (N.baseChange O K).lieLattice := by
  have : Fact (ringChar (IsLocalRing.ResidueField ↥𝒪[F])).Prime :=
    ⟨CharP.prime_ringChar (IsLocalRing.ResidueField ↥𝒪[F])⟩
  exact pointLieQuotientGalois_of_descendedCokernel O K M N Q₀ q₀ f hM hN hC hL hExp
    (fixedFieldIntegerAlgAut F) (coefficientAction_commutes F) hqP hkP hqL hkL

variable (hS : IsTorus S.toGrp)

local notation "hT" => IsTorus.baseChange hS

set_option maxHeartbeats 1000000 in
/-- Coefficient equivariance for a descended pair of models at two depths in
the shallow range, in terms of the models. -/
private theorem torusModelPointLieGalois_of_models
    (hPower : MinimalCongruentResiduePowerStatement.{u})
    (hLattice : CongruenceModelLieLatticeStatement.{u})
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r < s) (hs : s ≤ r + 1) (h₂r : s ≤ 2 * r)
    (M N : IntegralModel ↥𝒪[F] F S.toGrp) (φ : N.Hom M (𝟙 S.toGrp))
    (hM : M.IsSmooth) (hN : N.IsSmooth)
    (hp : M.baseChangeUnramified.integralPoints = minimalCongruentPoints F T hT r)
    (hq : N.baseChangeUnramified.integralPoints = minimalCongruentPoints F T hT s)
    (hCP : ConnectedSpace M.baseChangeUnramified.specialFibre.X.left)
    (hCQ : ConnectedSpace N.baseChangeUnramified.specialFibre.X.left)
    (hK : Smooth (GroupScheme.kernel (torusModelHomUnramified F S φ).specialFibreMap).X.hom) :
    PointLieQuotientGalois (fun σ g => rationalConjugate F K S.toGrp σ g)
      (modelGenericLieConjugate (G := S.toGrp) O K)
      (M.baseChange O K).integralPoints (N.baseChange O K).integralPoints
      (M.baseChange O K).lieLattice (N.baseChange O K).lieLattice := by
  have hP : (M.baseChange O K).IsSmooth := M.isSmooth_baseChange O K hM
  have hQ : (N.baseChange O K).IsSmooth := N.isSmooth_baseChange O K hN
  let : Smooth M.specialFibre.X.hom := smoothModelSpecialFibre M hM
  let : Smooth N.specialFibre.X.hom := smoothModelSpecialFibre N hN
  let : IsCommMonObj M.baseChangeUnramified.specialFibre.X :=
    commutativeModelSpecialFibre (M.baseChange O K) hP
  have hf : (GroupScheme.baseChange (baseMap (IsLocalRing.ResidueField ↥𝒪[F])
        (IsLocalRing.ResidueField O))).map φ.specialFibreMap ≫
        (M.specialFibreBaseChangeIso O K).hom =
      (N.specialFibreBaseChangeIso O K).hom ≫ (torusModelHomUnramified F S φ).specialFibreMap :=
    φ.specialFibreBaseChangeIso_naturality O K
  obtain ⟨V, q₀, ha, hm, hc, hC, hqP, hkP, hqL, hkL⟩ :=
    exists_affineCokernel_geometricComparison (IsLocalRing.ResidueField ↥𝒪[F])
      (IsLocalRing.ResidueField O) O φ.specialFibreMap
      (torusModelHomUnramified F S φ).specialFibreMap
      (N.specialFibreBaseChangeIso O K) (M.specialFibreBaseChangeIso O K) hf hCQ hCP hK
  let : IsAffineHom V.X.hom := ha
  let : Smooth V.X.hom := hm
  let : IsCommMonObj V.X := hc
  let : ConnectedSpace V.X.left := hC
  exact torusModelPointLieGalois_of_cokernel F S M N V q₀ (torusModelHomUnramified F S φ) hP hQ
    (congruenceSubgroup_le_of_depth F T hT hs hP hp hq)
    (maximalIdeal_smul_lieLattice_le_of_depth F T hT hLattice hs hP hQ hp hq)
    (pow_ringChar_mem_of_depth F T hT hPower hr hrs.le h₂r hs hp hq) hqP hkP hqL hkL

set_option maxHeartbeats 1000000 in
/-- Coefficient equivariance of a comparison of the point and Lie quotients
of the minimal congruent filtration in the shallow range. -/
private theorem minimalCongruentPointLieQuotientGalois
    (hD : MinimalCongruentUnramifiedDescentStatement.{u})
    (hImage : MinimalCongruentKernelImageStatement.{u})
    (hPower : MinimalCongruentResiduePowerStatement.{u})
    (hLattice : CongruenceModelLieLatticeStatement.{u})
    (r s : ℝ≥0) (hr : 0 < r) (hrs : r < s) (hs : s ≤ r + 1) (h₂r : s ≤ 2 * r) :
    PointLieQuotientGalois (fun σ g => rationalConjugate F K S.toGrp σ g)
      (modelGenericLieConjugate (G := S.toGrp) O K)
      (minimalCongruentPoints F T hT r) (minimalCongruentPoints F T hT s)
      (minimalCongruentLie F T hT r) (minimalCongruentLie F T hT s) := by
  obtain ⟨M, N, φ, hM, hN, hp, hq, hCP, hCQ, hK⟩ :=
    exists_descendedMinimalCongruentComparison F S hS hD hImage r s hrs
  have hP : (M.baseChange O K).IsSmooth := M.isSmooth_baseChange O K hM
  have hQ : (N.baseChange O K).IsSmooth := N.isSmooth_baseChange O K hN
  exact PointLieQuotientGalois.congr hp hq
    (lieLattice_eq_minimalCongruentLie F T hT r hP hp)
    (lieLattice_eq_minimalCongruentLie F T hT s hQ hq)
    (torusModelPointLieGalois_of_models F S hS hPower hLattice hr hrs hs h₂r M N φ hM hN
      hp hq hCP hCQ hK)

set_option maxHeartbeats 1000000 in
/-- The shallow-depth torus point and Lie quotients admit a comparison that
commutes with the coefficient action of the unramified Galois group. -/
theorem minimalCongruentMoyPrasad_shallow_galois
    (hD : MinimalCongruentUnramifiedDescentStatement.{u})
    (hImage : MinimalCongruentKernelImageStatement.{u})
    (hPower : MinimalCongruentResiduePowerStatement.{u})
    (hLattice : CongruenceModelLieLatticeStatement.{u})
    (r s : ℝ≥0) (hr : 0 < r) (hrs : r < s) (hs : s ≤ r + 1) (h₂r : s ≤ 2 * r) :
    ∃ e : minimalCongruentQuotient F T hT r s ≃*
        Multiplicative (minimalCongruentLieQuotient F T hT r s),
      ∀ (σ : K ≃ₐ[F] K) (g : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r),
        e (QuotientGroup.mk g) = Multiplicative.ofAdd (Submodule.Quotient.mk X) →
          ∃ (hg : rationalConjugate F K S.toGrp σ g.val ∈ minimalCongruentPoints F T hT r)
            (hX : (GenericLie.equiv O (T).toGrp).symm
                (Lie.baseChangeGaloisEquiv F K S.toGrp σ
                  (GenericLie.equiv O (T).toGrp X.val)) ∈ minimalCongruentLie F T hT r),
            e (QuotientGroup.mk ⟨_, hg⟩) = Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩) :=
  (minimalCongruentPointLieQuotientGalois F S hS hD hImage hPower hLattice r s hr hrs hs
    h₂r).exists_equiv

end Torus

end Langlands.Geometry.Building
