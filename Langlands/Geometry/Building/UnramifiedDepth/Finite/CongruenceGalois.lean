import Langlands.Geometry.Building.UnramifiedDepth.Finite.ProductGalois
import Langlands.Geometry.Building.KPMoyPrasadCongruenceExistenceProof
import Langlands.Geometry.Building.KPMoyPrasadEquivarianceTransport
import Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement
import Langlands.GroupScheme.IntegralModel.CongruenceLieCoefficientConjugation
import Langlands.Galois.Local.SeparableUnramifiedCompletion

/-! # Galois equivariance of the integer-shift Moy–Prasad comparison -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open UnramifiedCompletion (maximalIdeal_before_eq_span_uniformizer)

namespace Langlands.Geometry.Building

universe u

set_option quotPrecheck false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "H" => baseChanged F K G

private local instance : IsAffineHom (H).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F K))
  infer_instance

private local instance : Algebra ↥𝒪[F] O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] O K :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private theorem commutes_of_paired_values {Γ W : Type*} [Group Γ] [AddCommGroup W]
    {J : Subgroup Γ} {R S : AddSubgroup W} (f : Γ →* Γ) (d : W →+ W)
    (φ : MoyPrasadHom J R S) (hr : ∀ X ∈ R, d X ∈ R) (hs : ∀ X ∈ S, d X ∈ S)
    (hreps : ∀ g : J, ∃ (g' : J) (Y Y' : R),
      (g' : Γ) = f g ∧ (Y' : W) = d Y ∧
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk Y) ∧
      φ g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y')) :
    MoyPrasadHom.Commutes f d φ φ := by
  refine MoyPrasadHom.commutes_of_conjugate_representatives f d φ ?_
  intro g X hX
  obtain ⟨g', Y, Y', hg', hY', hy, hy'⟩ := hreps g
  have hXY : (X : W) - Y ∈ S := by
    have he := congrArg Multiplicative.toAdd (hX.symm.trans hy)
    have hd := QuotientAddGroup.eq_iff_sub_mem.mp he
    rwa [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub] at hd
  have hXY' : d X - Y' ∈ S := by
    have hd := hs _ hXY
    change d (X.val - Y.val) ∈ S at hd
    rwa [map_sub, ← hY'] at hd
  have hX' : d X ∈ R := hr X X.2
  have hgg' : (⟨f g, hg' ▸ g'.2⟩ : J) = g' := Subtype.ext hg'.symm
  refine ⟨hg' ▸ g'.2, hX', ?_⟩
  rw [hgg', hy']
  apply congrArg Multiplicative.ofAdd
  symm
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rwa [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]

section Truncation

variable {A E : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
  [Field E] [Algebra A E] [IsFractionRing A E]
  {I : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom I.X.hom]
  {N M : IntegralModel A E I} {n m : ℕ+}
  (f : rationalPoints I →* rationalPoints I) (d : GenericLie A I →+ GenericLie A I)
  (hN : N.IsSmooth) (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
  (hBound : N.lieLatticeAt m ≤ M.lieLatticeAt n)
  {J : Subgroup (rationalPoints I)} {R S : Submodule A (GenericLie A I)}
  (hJ : J = N.congruenceSubgroupAt n) (hR : R = N.lieLatticeAt n) (hS : S = M.lieLatticeAt n)

private theorem ofTruncated_value
    {g : J} {z : N.congruenceSubgroupAt n} {X : R} {Z : N.lieLatticeAt n}
    (hg : g.val = z.val) (hX : X.val = Z.val)
    (hz : N.congruenceLieHom hN hnm hm z = Multiplicative.ofAdd (Submodule.Quotient.mk Z)) :
    MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hBound hJ hR hS g =
      Multiplicative.ofAdd (QuotientAddGroup.mk X) := by
  subst J
  subst R
  subst S
  cases (show g = z from Subtype.ext hg)
  cases (show X = Z from Subtype.ext hX)
  change IntegralModel.truncatedCongruenceLieHom hN hnm hm hBound z =
    Multiplicative.ofAdd (Submodule.Quotient.mk Z)
  apply Multiplicative.toAdd.injective
  rw [IntegralModel.truncatedCongruenceLieHom_apply, hz]
  rfl

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency true in
private theorem commutes_of_congruence_representatives
    (hr : ∀ X ∈ R, d X ∈ R) (hs : ∀ X ∈ S, d X ∈ S)
    (hreps : ∀ g : N.congruenceSubgroupAt n, ∃ (g' : N.congruenceSubgroupAt n) (Y Y' : N.lieLatticeAt n),
      (g' : rationalPoints I) = f g ∧ (Y' : GenericLie A I) = d Y ∧
      N.congruenceLieHom hN hnm hm g = Multiplicative.ofAdd (Submodule.Quotient.mk Y) ∧
      N.congruenceLieHom hN hnm hm g' = Multiplicative.ofAdd (Submodule.Quotient.mk Y')) :
    let φ := MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hBound hJ hR hS
    MoyPrasadHom.Commutes f d φ φ := by
  let φ := MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hBound hJ hR hS
  change MoyPrasadHom.Commutes f d φ φ
  refine commutes_of_paired_values f d φ hr hs ?_
  intro g
  let z : N.congruenceSubgroupAt n := ⟨g, hJ ▸ g.2⟩
  obtain ⟨z', Y, Y', hz', hY', hY, hYconj⟩ := hreps z
  let g' : J := ⟨z', hJ.symm ▸ z'.2⟩
  let X : R := ⟨Y, hR.symm ▸ Y.2⟩
  let X' : R := ⟨Y', hR.symm ▸ Y'.2⟩
  have hφ : φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) :=
    ofTruncated_value hN hnm hm hBound hJ hR hS (z := z) (Z := Y) rfl rfl hY
  have hφ' : φ g' = Multiplicative.ofAdd (QuotientAddGroup.mk X') :=
    ofTruncated_value hN hnm hm hBound hJ hR hS (z := z') (Z := Y') rfl rfl hYconj
  exact ⟨g', X, X', hz', hY', hφ, hφ'⟩

end Truncation

private def HasCongruenceConjugateRepresentatives
    {A E : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Field E] [Algebra A E] [IsFractionRing A E]
    {I : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom I.X.hom]
    (N : IntegralModel A E I) (f : rationalPoints I →* rationalPoints I)
    (d : GenericLie A I →+ GenericLie A I) : Prop :=
  ∀ {n m : ℕ+} (hN : N.IsSmooth) (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (g : N.congruenceSubgroupAt n), ∃ (g' : N.congruenceSubgroupAt n) (Y Y' : N.lieLatticeAt n),
      (g' : rationalPoints I) = f g ∧ (Y' : GenericLie A I) = d Y ∧
      N.congruenceLieHom hN hnm hm g = Multiplicative.ofAdd (Submodule.Quotient.mk Y) ∧
      N.congruenceLieHom hN hnm hm g' = Multiplicative.ofAdd (Submodule.Quotient.mk Y')

section CoefficientAction

variable {R A k E : Type u} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
  [IsLocalRing A] [Field k] [Field E] [Algebra R k] [IsFractionRing R k]
  [Algebra R A] [Algebra A E] [IsFractionRing A E] [Algebra k E] [Algebra R E]
  [IsScalarTower R A E] [IsScalarTower R k E]
  {I : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom I.X.hom]

local notation "I_E" => baseChanged k E I

private local instance : IsAffineHom (I_E).X.hom := by
  change IsAffineHom (pullback.snd I.X.hom (baseMap k E))
  infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 1500 in
set_option backward.isDefEq.respectTransparency false in
private theorem hasCongruenceConjugateRepresentatives_of_fixed_generator
    (M₀ : IntegralModel R k I) (α : A ≃ₐ[R] A) (σ : E ≃ₐ[k] E)
    (hσ : (algebraMap A E).comp α.toRingHom = σ.toRingHom.comp (algebraMap A E))
    (d : GenericLie A I_E →+ GenericLie A I_E)
    (hd : ∀ X, (GenericLie.equiv A I_E).symm
      (Lie.baseChangeGaloisEquiv k E I σ (GenericLie.equiv A I_E X)) = d X)
    (hgen : ∀ n : ℕ+, ∃ a : ↥(IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A),
      (IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A) = Ideal.span {a.val} ∧ α a.val = a.val) :
    HasCongruenceConjugateRepresentatives (M₀.baseChange A E) (rationalConjugate k E I σ).toMonoidHom d := by
  intro n m hN hnm hm g
  let N := M₀.baseChange A E
  let f := (rationalConjugate k E I σ).toMonoidHom
  obtain ⟨a, hSpan, ha⟩ := hgen n
  obtain ⟨w, hw⟩ := (N.congruenceSubgroupEquiv n).surjective g
  let w' := M₀.coefficientConjugateKernel A E α n w
  let g' := N.congruenceSubgroupEquiv n w'
  subst g
  have hg' : g'.val = f (N.congruenceSubgroupEquiv n w) := by
    exact M₀.integralPointMap_coefficientConjugateSection A E α σ hσ w.val
  obtain ⟨Y, Y', hY', hY, hYconj⟩ :=
    M₀.congruenceLieHom_coefficientConjugateKernel_representatives A E α hN σ hσ
      hnm hm a hSpan ha w
  exact ⟨g', Y, Y', hg', hY'.trans (hd Y), hY, hYconj⟩

end CoefficientAction

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 1500 in
set_option backward.isDefEq.respectTransparency false in
private theorem hasCongruenceConjugateRepresentatives_baseChangeUnramified
    (M₀ : IntegralModel ↥𝒪[F] F G) (σ : K ≃ₐ[F] K) :
    HasCongruenceConjugateRepresentatives M₀.baseChangeUnramified
      (rationalConjugate F K G σ).toMonoidHom (genericLieGaloisMap G σ) := by
  let α := fixedFieldIntegerAlgAut F σ
  have hσ : (algebraMap O K).comp α.toRingHom = σ.toRingHom.comp (algebraMap O K) :=
    RingHom.ext fun x => Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut_coe F σ x
  have hgen (n : ℕ+) : ∃ a : ↥(IsLocalRing.maximalIdeal O ^ (n : ℕ) : Ideal O),
      (IsLocalRing.maximalIdeal O ^ (n : ℕ) : Ideal O) = Ideal.span {a.val} ∧ α a.val = a.val := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
    let b := integerToFixedField F π
    have hSpan : IsLocalRing.maximalIdeal O ^ (n : ℕ) = Ideal.span {b ^ (n : ℕ)} := by
      rw [maximalIdeal_before_eq_span_uniformizer F hπ, Ideal.span_singleton_pow]
    let a : (IsLocalRing.maximalIdeal O ^ (n : ℕ) : Ideal O) :=
      ⟨b ^ (n : ℕ), hSpan.symm ▸ Ideal.subset_span (by simp)⟩
    refine ⟨a, hSpan, ?_⟩
    change α (b ^ (n : ℕ)) = b ^ (n : ℕ)
    rw [map_pow, show α b = b from α.commutes π]
  exact @hasCongruenceConjugateRepresentatives_of_fixed_generator ↥𝒪[F] O F K
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ M₀ α σ hσ
    (genericLieGaloisMap G σ) (fun X => (genericLieGaloisMap_apply G σ X).symm) hgen

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency true in
/-- The truncated congruence–Lie comparison transports conjugate representatives
when the source model descends and both depth lattices are stable. -/
theorem MoyPrasadHom.ofTruncatedCongruenceLieHom_commutes_galois
    (M₀ : IntegralModel ↥𝒪[F] F G) {N M : IntegralModel O K H}
    (hN₀ : N = M₀.baseChangeUnramified) (hN : N.IsSmooth)
    {n m : ℕ+} (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hBound : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    {J : Subgroup (rationalPoints H)} {R S : Submodule O (GenericLie O H)}
    (hJ : J = N.congruenceSubgroupAt n) (hR : R = N.lieLatticeAt n) (hS : S = M.lieLatticeAt n)
    (σ : K ≃ₐ[F] K)
    (hr : ∀ X ∈ R, genericLieGaloisMap G σ X ∈ R)
    (hs : ∀ X ∈ S, genericLieGaloisMap G σ X ∈ S) :
    let φ := ofTruncatedCongruenceLieHom hN hnm hm hBound hJ hR hS
    Commutes (rationalConjugate F K G σ).toMonoidHom (genericLieGaloisMap G σ) φ φ := by
  let f := (rationalConjugate F K G σ).toMonoidHom
  let d := genericLieGaloisMap G σ
  have hReps : HasCongruenceConjugateRepresentatives N f d :=
    hN₀.symm ▸ hasCongruenceConjugateRepresentatives_baseChangeUnramified M₀ σ
  exact commutes_of_congruence_representatives f d hN hnm hm hBound hJ hR hS hr hs (hReps hN hnm hm)

set_option maxHeartbeats 1300000 in
private theorem congruenceData_surjective_and_kernel
    {I : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom I.X.hom]
    (B : MaximalUnramified.BuildingData F I) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) {r s : ℝ≥0} (hrs : r ≤ s) (hRange : MoyPrasadCongruenceRange r s)
    (D : B.MoyPrasadCongruenceData hT x r s) :
    Function.Surjective D.hom ∧ D.hom.ker =
      (B.minimalCongruentMoyPrasad hT x s).subgroupOf (B.minimalCongruentMoyPrasad hT x r) := by
  have hExist := moyPrasadCongruenceExistence.1 F I B hT x r s hrs hRange
  obtain ⟨φ, -, hsurj, hker, hUnique⟩ := hExist.2
  have hSpecified : B.IsMoyPrasadCongruenceHom hT x D.hom := ⟨D, rfl⟩
  rw [hUnique D.hom hSpecified]
  exact ⟨hsurj, hker⟩

namespace ParahoricBuildingData

variable (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)

local notation "L" => P.unramifiedApartmentLift.2
local notation "B" => (L).buildingData

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem galois_of_congruenceData {r s : ℝ≥0}
    (D : (B).MoyPrasadCongruenceData (L).centralizer_isTorus ((L).e x) r s)
    (M₀ : IntegralModel ↥𝒪[F] F G) (hD : D.source.model = M₀.baseChangeUnramified)
    (σ : K ≃ₐ[F] K) :
    MoyPrasadHom.Commutes (rationalConjugate F K G σ).toMonoidHom (genericLieGaloisMap G σ)
      D.hom D.hom := by
  have hle : D.n ≤ D.n + D.n := by
    change (D.n : ℕ) ≤ ((D.n + D.n : ℕ+) : ℕ)
    rw [PNat.add_coe]
    exact Nat.le_add_right _ _
  have hbound : ((D.n + D.n : ℕ+) : ℕ) ≤ 2 * (D.n : ℕ) := by
    rw [PNat.add_coe, two_mul]
  have hstable (v : ℝ≥0) (X : GenericLie O H)
      (hX : X ∈ (B).moyPrasadDepthLie (L).centralizer_isTorus ((L).e x) v) :
      genericLieGaloisMap G σ X ∈ (B).moyPrasadDepthLie (L).centralizer_isTorus ((L).e x) v :=
    (L).genericLieGaloisConjugate_mem_moyPrasadDepthLie x v σ hX
  have hcomm := @MoyPrasadHom.ofTruncatedCongruenceLieHom_commutes_galois F _ _ _ _ G _
    M₀ D.source.model D.denominator.model hD D.source.smooth D.n (D.n + D.n)
    hle hbound D.lattice_bound
    ((B).minimalCongruentMoyPrasad (L).centralizer_isTorus ((L).e x) r)
    ((B).moyPrasadDepthLie (L).centralizer_isTorus ((L).e x) r)
    ((B).moyPrasadDepthLie (L).centralizer_isTorus ((L).e x) s)
    D.points_eq D.source_lie_eq D.denominator_lie_eq σ (hstable r) (hstable s)
  exact hcomm

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem exists_congruenceData_of_model {r s r₀ : ℝ≥0}
    (hrs : r ≤ s) (hRange : MoyPrasadCongruenceRange r s) (k : ℕ+)
    (h₀ : r₀ < 1) (hr : r = r₀ + (k : ℕ)) (hupper : s ≤ r₀ + 2 * (k : ℕ))
    (N₀ : IntegralModel ↥𝒪[F] F G)
    (hN₀ : N₀.baseChangeUnramified.IsSmooth)
    (hp : N₀.baseChangeUnramified.integralPoints =
      (B).minimalCongruentMoyPrasad (L).centralizer_isTorus ((L).e x) r₀) :
    ∃ D : (B).MoyPrasadCongruenceData (L).centralizer_isTorus ((L).e x) r s,
      D.source.model = N₀.baseChangeUnramified := by
  have hExist := moyPrasadCongruenceExistence.1 F H (B) (L).centralizer_isTorus ((L).e x) r s hrs hRange
  let N : (B).MoyPrasadDepthModel (L).centralizer_isTorus ((L).e x) r₀ :=
    ⟨N₀.baseChangeUnramified, hN₀, hp⟩
  let M := (B).moyPrasadDepthModel (L).centralizer_isTorus ((L).e x) (s - (k : ℕ))
  obtain ⟨D, -, -, hD, -⟩ := hExist.1 r₀ k h₀ hr hupper N M
  exact ⟨D, hD⟩

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem hasGaloisMoyPrasadHom_of_congruenceData {r s : ℝ≥0}
    (hrs : r ≤ s) (hRange : MoyPrasadCongruenceRange r s)
    (D : (B).MoyPrasadCongruenceData (L).centralizer_isTorus ((L).e x) r s)
    (N₀ : IntegralModel ↥𝒪[F] F G) (hD : D.source.model = N₀.baseChangeUnramified) :
    P.HasGaloisMoyPrasadHom x r s := by
  have hProps := congruenceData_surjective_and_kernel (B) (L).centralizer_isTorus ((L).e x) hrs hRange D
  have hGal := galois_of_congruenceData P x D N₀ hD
  with_reducible_and_instances
    exact @MoyPrasadHom.HasEquivariantComparison.intro
      (rationalPoints H) (GenericLie O H) _ _
      ((B).minimalCongruentMoyPrasad (L).centralizer_isTorus ((L).e x) r)
      ((B).minimalCongruentMoyPrasad (L).centralizer_isTorus ((L).e x) s)
      ((B).moyPrasadDepthLie (L).centralizer_isTorus ((L).e x) r).toAddSubgroup
      ((B).moyPrasadDepthLie (L).centralizer_isTorus ((L).e x) s).toAddSubgroup
      (K ≃ₐ[F] K) (fun σ => (rationalConjugate F K G σ).toMonoidHom) (genericLieGaloisMap G)
      D.hom hProps.1 hProps.2 hGal

set_option maxHeartbeats 1300000 in
include hG hP h in
/-- Alternative (2) admits a Galois-equivariant comparison at the chosen lift.
Use the base-changed shallow model for the numerator of the truncation. -/
theorem hasGaloisMoyPrasadHom_of_congruence {r s : ℝ≥0}
    (hrs : r ≤ s) (hRange : MoyPrasadCongruenceRange r s) : P.HasGaloisMoyPrasadHom x r s := by
  have ⟨r₀, n, h₀, hn, hr, hupper⟩ := hRange
  let k : ℕ+ := ⟨n, hn⟩
  let N₀ := P.moyPrasadModel hG hP h x r₀
  have hN₀ : N₀.baseChangeUnramified.IsSmooth :=
    N₀.isSmooth_baseChange O K (P.moyPrasadModel_isSmooth hG hP h x r₀)
  have hp := P.moyPrasadModel_unramifiedIntegralPoints hG hP h x r₀
  obtain ⟨D, hD⟩ := exists_congruenceData_of_model P x hrs hRange k h₀ hr hupper N₀ hN₀ hp
  exact hasGaloisMoyPrasadHom_of_congruenceData P x hrs hRange D N₀ hD

include hG hP h in
/-- At any of the three admissible depth ranges there is a comparison over the
maximal unramified field which commutes with the coefficient automorphisms. -/
theorem hasGaloisMoyPrasadHom {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hAlt : MoyPrasadAlternative F G r s) :
    P.HasGaloisMoyPrasadHom x r s := by
  rcases hAlt with ⟨hWeak, hs⟩ | hRange | ⟨hs, hs'⟩
  · exact P.hasGaloisMoyPrasadHom_of_weaklyInduced x hr hrs hs hWeak
  · exact P.hasGaloisMoyPrasadHom_of_congruence hG hP h x hrs hRange
  · exact P.hasGaloisMoyPrasadHom_of_assembly x hr hrs hs (hs.trans hs')

end ParahoricBuildingData

end Langlands.Geometry.Building
