import Langlands.Geometry.Building.TameDescent.RamifiedBaseChangeData
import Langlands.Geometry.Building.TameDescent.RamifiedProductEquivarianceDescent
import Langlands.Geometry.Building.TameDescent.RamifiedRootFiltration
import Langlands.Geometry.Building.TameDescent.RamifiedPointTransport
import Langlands.Geometry.Building.TameDescent.MaximalUnramifiedRadical
import Langlands.Geometry.Building.TameDescent.RadicalExtension
import Langlands.Geometry.Building.TameDescent.MaximalUnramifiedOrder
import Langlands.Geometry.Building.TameDescent.GaloisAction
import Langlands.Geometry.Building.MaximalUnramifiedBuildingExistence
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer
import Langlands.Geometry.Building.UnramifiedOmegaGaloisStable
import Langlands.Geometry.Building.KPMoyPrasadRamifiedDepths
import Langlands.Geometry.Building.KPMoyPrasadEquivarianceTransport
import Langlands.Geometry.Building.KPMoyPrasadBaseProductCongruenceRangeProof
import Langlands.Geometry.Building.KPMoyPrasadProductEquivariance
import Langlands.Geometry.Building.KPMoyPrasadProductGaloisProof
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedFactorization
import Langlands.Geometry.Building.TorusFiltration.QuotientDegreePower
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity

/-! # Equivariance of the specified product Moy–Prasad comparison

Proof of `MoyPrasadProductEquivarianceStatement` (Kaletha–Prasad, Theorem 13.5.1 (2),
alternative (1), weakly induced case). Automorphism equivariance over the maximal unramified
field is reduced to the congruence range by base change to the maximal unramified field of a
tamely ramified radical extension of large ramification index, prime to the residue
characteristic and to the degrees of the relevant splitting and tame fields. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building.MaximalUnramified

section Tame

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : IntermediateField F (SeparableClosure F)}
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]
  [FiniteDimensional F L] [ValuativeExtension F L]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance tameExistenceAffine :
    IsAffineHom (baseChanged (inertiaFixedField F) (inertiaFixedField L) H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom
    (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)))
  infer_instance

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "Ω" => SeparableClosure F
local notation "T'" X => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap K K')) X

set_option maxHeartbeats 2000000 in
/-- An induced torus over `K` stays induced over `K'`: a finite Galois splitting field `N` of
it inside `F^sep` and `K'` both embed in the field generated over `K'` by the image of `N`. -/
theorem isInducedTorus_baseChange_maximalUnramified [FiniteDimensional K K'] [IsGalois K K']
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (hT : IsInducedTorus T) :
    IsInducedTorus (T' T) := by
  obtain ⟨N, hNfin, hNgal, hN⟩ := hT.exists_intermediateField_splitting (C := Ω)
  let hj₁ := sepClosureEquiv_algebraMap F L j hj
  exact @inducedCommonSplitting K K' N (transportedCompositum j.toRingEquiv hj₁ N) _ _ _ _ _ _
    (transportedCompositum.instAlgebraBase j.toRingEquiv hj₁ N) _
    (transportedCompositum.instAlgebraTop j.toRingEquiv hj₁ N)
    (transportedCompositum.instIsScalarTowerBase j.toRingEquiv hj₁ N)
    (transportedCompositum.instIsScalarTowerTop j.toRingEquiv hj₁ N)
    hNfin hNgal
    (transportedCompositum.instFiniteDimensional j.toRingEquiv hj₁ N)
    (transportedCompositum.instIsGalois j.toRingEquiv hj₁ N)
    T hT hN

omit [Algebra K K'] [FiniteDimensional F L] in
open scoped ValuativeRel in
set_option maxHeartbeats 1000000 in
/-- An integer `e` prime to the residue characteristic of `F` is a unit of the valuation ring
of `K'`. -/
theorem isUnit_natCast_of_not_dvd {e : ℕ} (hp : ¬ ringChar 𝓀[F] ∣ e) :
    IsUnit (e : (valuation L).valuationSubring) := by
  rw [valuationSubring_eq L]
  apply isUnit_natCast_fixedFieldIntegers_of_coprime L e
  have hchar : ringChar (IsLocalRing.ResidueField (fixedFieldIntegers L)) = ringChar 𝓀[F] := by
    let : Algebra 𝓀[L] (IsLocalRing.ResidueField (fixedFieldIntegers L)) :=
      (residueToFixedField L).toAlgebra
    rw [← Algebra.ringChar_eq 𝓀[L] (IsLocalRing.ResidueField (fixedFieldIntegers L)),
      ringChar_residueField_eq (A := F) (B := L)]
  rw [hchar]
  exact Nat.coprime_comm.mp ((CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd.mpr hp)

set_option maxHeartbeats 1000000 in
/-- Base-changed building data over `K'` exist for `B` when `[K' : K]` is prime to the degree
of a finite Galois splitting field of the centralizer torus of `B`. -/
theorem exists_baseChange_of_coprime (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) [FiniteDimensional K K'] [IsGalois K K']
    (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hE : IsSplitTorus (baseChanged K E B.centralizer.Z))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E)) :
    Nonempty (IntegerValuationBuildingData.BaseChange (valuation L) B) := by
  have hH : IsConnectedReductive (baseChanged K K' H) :=
    isConnectedReductive_baseChanged K K' H B.isConnectedReductive
  have hi := isMaximalSplitTorus_baseChange_of_coprime F L j hj E hc B.centralizer
    B.isMaximalSplitTorus hT hE
  have := mono_of_isMaximalSplitTorus hi
  obtain ⟨A, C, hA⟩ := quasiSplitIntegerApartmentExistence K' (valuation L)
    (valuation_surjective L) (valuationSubring_isHenselian L) (baseChanged K K' H)
    (isQuasiSplit L hH) _ _ hi
  exact ⟨{ isConnectedReductive := hH
           isMaximalSplitTorus := hi
           reference := C
           apartment := A
           isOmegaCompatible := hA.of_centralizerDatum (valuation L) _ }⟩

set_option maxHeartbeats 4000000 in
/-- **Equivariance from tame base-change fields.** Let `K'/K` be finite Galois, induced by a
finite extension `L/F` of ramification index `e`, with `[K' : K]` a unit of the valuation ring
of `K'` and prime to the degrees of finite Galois splitting fields `E`, `E'` of the centralizer
tori of `B`, `B'` and of finite tame extensions `M`, `M'` over which these tori become induced.
Let `0 < n ≤ m ≤ 2n` be depths in the congruence range with `n ≤ e·r`, `m ≤ e·s`, at which the
depth-`m/e` subgroup of `B'` at `x'` is the depth-`s` subgroup. Then an automorphism `θ`
transporting `x` to `x'` commutes with the specified product comparisons at depths `(r, s)`. -/
theorem BuildingData.productHom_commutes_of_tameFields
    [FiniteDimensional K K'] [IsGalois K K']
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ} (he : IsRamificationIndex F L e)
    (he₀ : 0 < e) (hdeg : IsUnit ((Module.finrank K K' : ℕ) : (valuation L).valuationSubring))
    (hw : ∀ (σ : K' ≃ₐ[K] K') (t : K'ˣ),
      IntegerValuation.order (valuation L) (Units.map σ.toMonoidHom t) =
        IntegerValuation.order (valuation L) t)
    {B B' : BuildingData F H} (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT'))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hE : IsSplitTorus (baseChanged K E B.centralizer.Z))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E))
    (E' : IntermediateField K Ω) [FiniteDimensional K E'] [IsGalois K E']
    (hE' : IsSplitTorus (baseChanged K E' B'.centralizer.Z))
    (hc' : (Module.finrank K K').Coprime (Module.finrank K E'))
    (M : IntermediateField K Ω) [FiniteDimensional K M]
    (hMc : (Module.finrank K K').Coprime (Module.finrank K M))
    (hM : IsTamelyRamifiedOverUnramifiedClosure F M)
    (hMT : IsInducedTorus
      ((CommGroupScheme.baseChange (algebraBaseMap K M)).obj (B.centralizerTorus hT)))
    (M' : IntermediateField K Ω) [FiniteDimensional K M']
    (hMc' : (Module.finrank K K').Coprime (Module.finrank K M'))
    (hM' : IsTamelyRamifiedOverUnramifiedClosure F M')
    (hMT' : IsInducedTorus
      ((CommGroupScheme.baseChange (algebraBaseMap K M')).obj (B'.centralizerTorus hT')))
    {θ : H ≅ H} {x : B.Apartment} {x' : B'.Apartment}
    (hθ : B.AutomorphismMapsPoint B' θ x x')
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    {n m : ℝ≥0} (hn : 0 < n) (hnm : n ≤ m) (hm : m ≤ 2 * n)
    (hrange : MoyPrasadCongruenceRange n m)
    (hnr : n ≤ (e : ℝ≥0) * r) (hms : m ≤ (e : ℝ≥0) * s)
    (hwin : B'.minimalCongruentMoyPrasad hT' x' (m / e) =
      B'.minimalCongruentMoyPrasad hT' x' s)
    {φ : B.UnramifiedMoyPrasadHom hT x r s} {φ' : B'.UnramifiedMoyPrasadHom hT' x' r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hφ' : B'.IsMoyPrasadProductHom hT' x' hr hrs hs hWeak' φ') :
    MoyPrasadHom.Commutes (rationalPoints.map θ.hom)
      (GenericLie.map (fixedFieldIntegers F) θ.hom).toAddMonoidHom φ φ' := by
  have hex : UnramifiedMoyPrasadProductExistenceStatement.{u} :=
    (moyPrasadProductExistence unramifiedMoyPrasadOrderedFactors
      unramifiedMoyPrasadRestrictionAssembly unramifiedMoyPrasadLieGrading
      unramifiedMoyPrasadRootComparison).1
  have hcong : UnramifiedMoyPrasadProductCongruenceRangeStatement.{u} :=
    unramifiedMoyPrasadProductCongruenceRange
  obtain ⟨R⟩ := exists_baseChange_of_coprime j hj B hT E hE hc
  obtain ⟨R'⟩ := exists_baseChange_of_coprime j hj B' hT' E' hE' hc'
  have hC : IsTorus R.buildingData.centralizer.Z := hT.baseChange
  have hC' : IsTorus R'.buildingData.centralizer.Z := hT'.baseChange
  have hWeakC : IsWeaklyInducedTorus L
      (BuildingData.centralizerTorus (F := L) R.buildingData hC) :=
    isWeaklyInducedTorus_baseChange F L j hj (B.centralizerTorus hT) M hMc hM hMT
  have hWeakC' : IsWeaklyInducedTorus L
      (BuildingData.centralizerTorus (F := L) R'.buildingData hC') :=
    isWeaklyInducedTorus_baseChange F L j hj (B'.centralizerTorus hT') M' hMc' hM' hMT'
  obtain ⟨D⟩ := nonemptyWeaklyInducedFactorization F (B.centralizerTorus hT) hT hWeak
  obtain ⟨D'⟩ := nonemptyWeaklyInducedFactorization F (B'.centralizerTorus hT') hT' hWeak'
  have hU : IsInducedTorus (T' D.induced) :=
    isInducedTorus_baseChange_maximalUnramified j hj D.induced D.isInduced
  have hU' : IsInducedTorus (T' D'.induced) :=
    isInducedTorus_baseChange_maximalUnramified j hj D'.induced D'.isInduced
  have := D.isInduced.isAffine
  have := hU.isAffine
  have := D'.isInduced.isAffine
  have := hU'.isAffine
  have horder (t : Kˣ) : IntegerValuation.order (valuation L)
      (Units.map (algebraMap K K').toMonoidHom t) =
        (e : ℝ) * IntegerValuation.order (valuation F) t := by
    rw [hj]
    exact inertiaFixedFieldMap_order F L j he t
  have hnt : ∃ t : Kˣ, IntegerValuation.order (valuation F) t ≠ 0 := by
    obtain ⟨t, ht⟩ := exists_order_eq_one F
    exact ⟨t, by rw [ht]; exact one_ne_zero⟩
  have hc₀ : (0 : ℝ) < e := Nat.cast_pos.mpr he₀
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨ε, -, hε, hεF, -, -, -⟩ := IntegerValuation.exists_mulDepth_apartment_comparison
    B.isConnectedReductive B.isMaximalSplitTorus (valuation L) hc₀ horder hnt B.centralizer
    B.apartment B.isOmegaCompatible R.apartment R.centralizerData.bijective R.isOmegaCompatible
  obtain ⟨ε', Φ', hε', hεF', hΦ', hΦg', hinj'⟩ :=
    IntegerValuation.exists_mulDepth_apartment_comparison
      B'.isConnectedReductive B'.isMaximalSplitTorus (valuation L) hc₀ horder hnt B'.centralizer
      B'.apartment B'.isOmegaCompatible R'.apartment R'.centralizerData.bijective
      R'.isOmegaCompatible
  have hy' : ∀ σ : K' ≃ₐ[K] K',
      RootFunctionFamily.galoisAction K K' B'.S H σ (ε' x').val = (ε' x').val := by
    have : IsAffineHom B'.S.X.hom := B'.isMaximalSplitTorus.1.2.isAffineHom
    have := mono_of_isMaximalSplitTorus R'.isMaximalSplitTorus
    have hstab := IntegerValuation.IsOmegaCompatible.galoisStable_of_centralizerDatum K K' B'.i
      (valuation L) hw R'.isConnectedReductive R'.isMaximalSplitTorus R'.apartment
      R'.centralizerData R'.isOmegaCompatible
    intro σ
    have hmem := hstab σ (ε' x').val (ε' x').mem
    have h := hinj' (a₁ := ⟨_, hmem⟩) (a₂ := ε' x')
      (RootFunctionFamily.fieldRestrict_galoisAction σ (ε' x').val)
    exact congrArg KPApartmentData.Apartment.val h
  have hθ' := IntegerValuationBuildingData.automorphismMapsPoint_baseChangeData B B'
    R.isConnectedReductive R.isMaximalSplitTorus R'.isMaximalSplitTorus R.apartment R'.apartment
    R.centralizerData R'.centralizerData R.isOmegaCompatible R'.isOmegaCompatible ε ε' Φ' hε hε'
    hinj' hΦ' hΦg' hθ
  exact BuildingData.productHom_commutes_of_tameBaseChange hex hcong j hj he he₀ hdeg R R' hT hT'
    hC hC' hWeak hWeak' hWeakC hWeakC' E hE hc E' hE' hc' D hU D' hU' (hεF x) (hεF' x') hy' hθ'
    hr hrs hs hn hnm hm hrange hnr hms hwin hφ hφ'

end Tame

end Langlands.Geometry.Building.MaximalUnramified

namespace Langlands.Geometry.Building

open MaximalUnramified

private local instance baseChangeUnramifiedAffine {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom
    (baseMap F (inertiaFixedField F)))
  infer_instance

set_option maxHeartbeats 4000000 in
/-- **Automorphism equivariance over the maximal unramified field.** In the weakly induced
case, the specified product comparisons at points transported by an automorphism `θ` commute
with `θ`, and `θ` carries the depth-`r` and depth-`s` groups and lattices at `x` to those
at `x'`. -/
theorem unramifiedMoyPrasadProductEquivariance :
    UnramifiedMoyPrasadProductEquivarianceStatement.{u} := by
  intro F _ _ _ _ H _ B B' hT hT' hWeak hWeak' θ x x' hθ r s hr hrs hs φ φ' hφ hφ' f δ
  refine ⟨fun v _ => ⟨B.map_minimalCongruentMoyPrasad_of_mapsPoint B' hT hT' hθ v,
    B.map_moyPrasadDepthLie_of_mapsPoint B' hT hT' hθ v⟩, ?_⟩
  obtain ⟨SE⟩ : Nonempty (LocalTorusSplittingData F (B.centralizerTorus hT)) :=
    ⟨localTorusSplittingData F _ hT⟩
  obtain ⟨SE'⟩ : Nonempty (LocalTorusSplittingData F (B'.centralizerTorus hT')) :=
    ⟨localTorusSplittingData F _ hT'⟩
  obtain ⟨M, hMfin, hM, hMT⟩ := id hWeak
  obtain ⟨M', hMfin', hM', hMT'⟩ := id hWeak'
  obtain ⟨E₀, hwin⟩ := moyPrasadIntegralDepthWindow F H B B' hT hT' x x' r s hr hrs hs
  let d := Module.finrank (inertiaFixedField F) SE.L * Module.finrank (inertiaFixedField F) SE'.L *
    Module.finrank (inertiaFixedField F) M * Module.finrank (inertiaFixedField F) M'
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Module.finrank_pos
    Module.finrank_pos) Module.finrank_pos) Module.finrank_pos
  obtain ⟨e, heE, -, hp, hcop⟩ := exists_large_tame_odd_coprime F E₀ d hd
  obtain ⟨he₀, n, m, hn, hnm, hm, hrange, hnr, hms, -, hws⟩ := hwin e heE
  obtain ⟨-, -, hwm, -⟩ := hws ((m : ℝ≥0) / e) ⟨le_rfl, hms⟩
  obtain ⟨L, hLfin, h⟩ := tameRadicalLocalExtension F e hp
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  let := FiniteExtension.isLocalField F L
  let := Langlands.GaloisCohomology.Local.spectral_valuativeExtension F L
  let := Langlands.GaloisCohomology.Local.valuation_hasExtension F L
  obtain ⟨-, hram, -, β, hβ, -, hLβ⟩ := h
  obtain ⟨j⟩ : Nonempty (SeparableClosure F ≃ₐ[L] SeparableClosure L) :=
    ⟨intermediateSepClosureEquiv F L⟩
  let : Algebra (inertiaFixedField F) (inertiaFixedField L) :=
    (inertiaFixedFieldMap F L j).toAlgebra
  obtain ⟨hdim, hgal, -⟩ := maximalUnramifiedRadical F L e hp β hβ hLβ j
  have : FiniteDimensional (inertiaFixedField F) (inertiaFixedField L) :=
    FiniteDimensional.of_finrank_pos (hdim ▸ he₀)
  have hw := inertiaFixedFieldMap_order_galois F L j
  have hcop' (k : ℕ) (hk : k ∣ d) :
      (Module.finrank (inertiaFixedField F) (inertiaFixedField L)).Coprime k :=
    hdim ▸ hcop.coprime_dvd_right hk
  have he : (0 : ℝ≥0) < e := Nat.cast_pos.mpr he₀
  exact BuildingData.productHom_commutes_of_tameFields j rfl hram he₀
    (by rw [hdim]; exact isUnit_natCast_of_not_dvd hp) hw hT hT' hWeak hWeak'
    SE.L SE.splits (hcop' _ (((dvd_mul_right _ _).mul_right _).mul_right _))
    SE'.L SE'.splits (hcop' _ (((dvd_mul_left _ _).mul_right _).mul_right _))
    M (hcop' _ ((dvd_mul_left _ _).mul_right _)) hM hMT
    M' (hcop' _ (dvd_mul_left _ _)) hM' hMT'
    hθ hr hrs hs (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnm) (by exact_mod_cast hm) hrange
    (by rw [mul_comm]; exact (div_le_iff₀ he).mp hnr)
    (by rw [mul_comm]; exact (div_le_iff₀ he).mp hms) hwm hφ hφ'

/-- **KP Theorem 13.5.1 (2) over the base field, weakly induced case.** Given the transport of
rational automorphisms to the lifted apartment points, the specified product comparison over
`F` is equivariant: it is read off at the chosen apartment lift, where the unramified
equivariance applies. -/
theorem UnramifiedMoyPrasadProductEquivarianceStatement.base
    (hU : UnramifiedMoyPrasadProductEquivarianceStatement.{u}) :
    BaseMoyPrasadProductEquivarianceStatement.{u} := by
  intro hLift F _ _ _ _ G _ P hG hP h θ x x' hθ _ r s hr hrs hs φ φ' hφ hφ'
  have hθK := hLift F G P hP θ x x' hθ _ _ P.unramifiedApartmentLift.2
    P.unramifiedApartmentLift.2
  refine P.moyPrasadEquivariantAt_of_productInLift hG hP h hr hrs hs hθK ?_ hφ hφ'
  intro hWeak hWeak' φK φK' hφK hφK'
  exact (hU F _ _ _ _ _ hWeak hWeak' _ _ _ hθK r s hr hrs hs φK φK' hφK hφK').2

/-- **KP Theorem 13.5.1 (2), alternative (1).** The specified product comparison is
equivariant under automorphisms transporting the points and under the Galois action on
coefficients, and its base-field form is equivariant given the transport of automorphisms to
the lifted apartment points. -/
theorem moyPrasadProductEquivariance : MoyPrasadProductEquivarianceStatement.{u} :=
  ⟨unramifiedMoyPrasadProductEquivariance, unramifiedMoyPrasadProductGalois,
    UnramifiedMoyPrasadProductEquivarianceStatement.base unramifiedMoyPrasadProductEquivariance⟩

end Langlands.Geometry.Building
