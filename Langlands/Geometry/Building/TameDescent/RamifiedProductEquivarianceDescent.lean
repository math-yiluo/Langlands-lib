import Langlands.Geometry.Building.TameDescent.RamifiedProductEquivariance
import Langlands.Geometry.Building.KPMoyPrasadProductExistenceProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadOrderedFactorsProof
import Langlands.Geometry.Building.KPMoyPrasadRestrictionAssemblyProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadLieGradingProof
import Langlands.Geometry.Building.KPMoyPrasadRootComparisonProof
import Langlands.Geometry.Building.KPMoyPrasadProductCongruenceRangeProof

/-! # Equivariance of the product comparison by tame base change -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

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
private local instance tameDescentAffine :
    IsAffineHom (baseChanged (inertiaFixedField F) (inertiaFixedField L) H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom
    (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)))
  infer_instance

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "O" => fixedFieldIntegers F
local notation "Ω" => SeparableClosure F
local notation "T'" X => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap K K')) X
local notation "ιP" => rationalExtend (inertiaFixedField F) (inertiaFixedField L) H

namespace BuildingData

set_option maxHeartbeats 2000000 in
/-- **Equivariance of the product comparison by tame base change.** Let `K'/K` be the finite
Galois extension of maximal unramified fields induced by a finite extension `L/F` with
ramification index `e`, of degree a unit in the valuation ring of `L` and prime to the degrees
of finite Galois splitting fields `E`, `E'` of the centralizer tori of `B` and `B'`. Let `R`,
`R'` be base changes of `B`, `B'` to `K'` with weakly induced centralizer tori, and `D`, `D'`
induced power factorizations whose induced tori stay induced over `K'`. Let `y`, `y'` be points
of the upper apartments at which the nonzero root filtrations of `B` at `x` and of `B'` at `x'`
are the preimages at `e` times the depth, with `y'` fixed by `Gal(K'/K)`, and suppose the base
change of `θ` maps `y` to `y'`. Let `0 < n ≤ m ≤ 2n` be depths in the congruence range with
`n ≤ e·r` and `m ≤ e·s`, at which the depth-`m/e` subgroup of `B'` at `x'` is the depth-`s`
subgroup. Then `θ` commutes with the specified product comparisons of `B` at `x` and of `B'`
at `x'` at depths `(r, s)`. -/
theorem productHom_commutes_of_tameBaseChange
    (hex : UnramifiedMoyPrasadProductExistenceStatement.{u})
    (hcong : UnramifiedMoyPrasadProductCongruenceRangeStatement.{u})
    [FiniteDimensional K K'] [IsGalois K K']
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ} (he : IsRamificationIndex F L e)
    (he₀ : 0 < e) (hdeg : IsUnit ((Module.finrank K K' : ℕ) : (valuation L).valuationSubring))
    {B B' : BuildingData F H} (R : IntegerValuationBuildingData.BaseChange (valuation L) B)
    (R' : IntegerValuationBuildingData.BaseChange (valuation L) B')
    (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
    (hC : IsTorus R.buildingData.centralizer.Z) (hC' : IsTorus R'.buildingData.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT'))
    (hWeakC : IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC))
    (hWeakC' :
      IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R'.buildingData hC'))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hE : IsSplitTorus (baseChanged K E B.centralizer.Z))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E))
    (E' : IntermediateField K Ω) [FiniteDimensional K E'] [IsGalois K E']
    (hE' : IsSplitTorus (baseChanged K E' B'.centralizer.Z))
    (hc' : (Module.finrank K K').Coprime (Module.finrank K E'))
    (D : WeaklyInducedFactorization F (B.centralizerTorus hT)) [IsAffine D.induced.X.left]
    [IsAffine (T' D.induced).X.left] (hU : IsInducedTorus (T' D.induced))
    (D' : WeaklyInducedFactorization F (B'.centralizerTorus hT')) [IsAffine D'.induced.X.left]
    [IsAffine (T' D'.induced).X.left] (hU' : IsInducedTorus (T' D'.induced))
    {x : B.Apartment} {x' : B'.Apartment} {y : R.buildingData.Apartment}
    {y' : R'.buildingData.Apartment}
    (hF : ∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange (algebraBaseMap K K') B.S a) ((e : ℝ) * r)).comap ιP)
    (hF' : ∀ a : characterLattice B'.S, a ≠ 0 → ∀ r : ℝ, B'.apartment.filtration x' a r =
      (R'.buildingData.apartment.filtration y'
        (characterLattice.baseChange (algebraBaseMap K K') B'.S a) ((e : ℝ) * r)).comap ιP)
    (hy' : ∀ σ : K' ≃ₐ[K] K', RootFunctionFamily.galoisAction K K' B'.S H σ y'.val = y'.val)
    {θ : H ≅ H}
    (hθ : BuildingData.AutomorphismMapsPoint (F := L) R.buildingData R'.buildingData
      ((GroupScheme.baseChange (algebraBaseMap K K')).mapIso θ) y y')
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
      (GenericLie.map O θ.hom).toAddMonoidHom φ φ' := by
  obtain ⟨ψ, hψ⟩ :=
    exists_isMoyPrasadProductHom (F := L) hex R.buildingData hC y hn hnm hm hWeakC
  obtain ⟨ψ', hψ'⟩ :=
    exists_isMoyPrasadProductHom (F := L) hex R'.buildingData hC' y' hn hnm hm hWeakC'
  obtain ⟨hfr, hsq⟩ := baseChange_productHom_commutes_of_comparison j hj he he₀ B R hT hC hWeak
    hWeakC E hE hc D hU x y hF hnr hms hφ hψ
  obtain ⟨hfr', hsq'⟩ := baseChange_productHom_commutes_of_comparison j hj he he₀ B' R' hT' hC'
    hWeak' hWeakC' E' hE' hc' D' hU' x' y' hF' hnr hms hφ' hψ'
  have hker := productHom_eq_one_of_baseChange hex j hj he he₀ hdeg B' R' hT' hC' hWeak' hWeakC'
    E' hE' hc' x' y' hF' hy' hwin hφ' hψ'
  have hup := IsMoyPrasadProductHom.commutes_of_congruenceRange (F := L) hcong hθ hrange hψ hψ'
  exact MoyPrasadHom.Commutes.of_lifted_square_of_kernel
    (fun g => rationalExtend_map K K' θ.hom g) (fun X => baseChangeMap_genericLie_map θ.hom X)
    hfr.1 hfr'.1 (fun X hX => AddSubgroup.mem_comap.mpr (hfr.2 X hX))
    (fun X hX => AddSubgroup.mem_comap.mpr (hfr'.2 X hX))
    (IsMoyPrasadProductHom.surjective_and_eq_one_iff hex hφ').1 hker hsq hsq' hup

end BuildingData

set_option maxHeartbeats 4000000 in
/-- **Equivariance of the product comparison by tame base change.** Let `L/F` be a finite
extension of non-archimedean local fields inside a separable closure of `F`, with ramification
index `e > 0`, whose maximal unramified fields `K → K'` form a finite Galois extension of degree
a unit in the valuation ring of `L` and prime to the degrees of finite Galois splitting fields
`E`, `E'` of the centralizer tori of building data `B`, `B'` of `H` over `K`. Let `R`, `R'` be
base changes of `B`, `B'` to `K'` with weakly induced centralizer tori, and `D`, `D'` induced
power factorizations of the centralizer tori of `B`, `B'` whose induced tori stay induced over
`K'`. Let `x`, `x'`, `y`, `y'` be points of the apartments of `B`, `B'`, `R`, `R'` such that
every nonzero root filtration of `B` at `x` (of `B'` at `x'`) and depth `r` is the preimage
under `H(K) → H(K')` of the filtration of the pulled back character at `y` (at `y'`) and depth
`e·r`, with `y'` fixed by `Gal(K'/K)`, and let `θ` be an automorphism of `H` whose base change
maps `y` to `y'`. Let `0 < r ≤ s ≤ 2r` and `0 < n ≤ m ≤ 2n` with `(n, m)` in the congruence
range, `n ≤ e·r`, `m ≤ e·s`, and the depth-`m/e` subgroup of `B'` at `x'` equal to the depth-`s`
subgroup. Then `θ` commutes with the specified product comparisons of `B` at `x` and of `B'` at
`x'` at depths `(r, s)`. -/
def RamifiedProductEquivarianceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : IntermediateField F (SeparableClosure F))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra (inertiaFixedField F) (inertiaFixedField L)]
    [FiniteDimensional F L] [ValuativeExtension F L]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    [FiniteDimensional (inertiaFixedField F) (inertiaFixedField L)]
    [IsGalois (inertiaFixedField F) (inertiaFixedField L)]
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L),
    algebraMap (inertiaFixedField F) (inertiaFixedField L) = inertiaFixedFieldMap F L j →
    ∀ {e : ℕ}, IsRamificationIndex F L e → 0 < e →
    IsUnit ((Module.finrank (inertiaFixedField F) (inertiaFixedField L) : ℕ) :
      (valuation L).valuationSubring) →
    ∀ {B B' : BuildingData F H} (R : IntegerValuationBuildingData.BaseChange (valuation L) B)
      (R' : IntegerValuationBuildingData.BaseChange (valuation L) B')
      (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
      (hC : IsTorus R.buildingData.centralizer.Z) (hC' : IsTorus R'.buildingData.centralizer.Z)
      (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
      (hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT')),
    IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC) →
    IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R'.buildingData hC') →
    ∀ (E : IntermediateField (inertiaFixedField F) (SeparableClosure F))
      [FiniteDimensional (inertiaFixedField F) E] [IsGalois (inertiaFixedField F) E],
    IsSplitTorus (baseChanged (inertiaFixedField F) E B.centralizer.Z) →
    (Module.finrank (inertiaFixedField F) (inertiaFixedField L)).Coprime
      (Module.finrank (inertiaFixedField F) E) →
    ∀ (E' : IntermediateField (inertiaFixedField F) (SeparableClosure F))
      [FiniteDimensional (inertiaFixedField F) E'] [IsGalois (inertiaFixedField F) E'],
    IsSplitTorus (baseChanged (inertiaFixedField F) E' B'.centralizer.Z) →
    (Module.finrank (inertiaFixedField F) (inertiaFixedField L)).Coprime
      (Module.finrank (inertiaFixedField F) E') →
    ∀ (D : WeaklyInducedFactorization F (B.centralizerTorus hT)) [IsAffine D.induced.X.left]
      [IsAffine (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
        (baseMap (inertiaFixedField F) (inertiaFixedField L))) D.induced).X.left],
    IsInducedTorus (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
        (baseMap (inertiaFixedField F) (inertiaFixedField L))) D.induced) →
    ∀ (D' : WeaklyInducedFactorization F (B'.centralizerTorus hT')) [IsAffine D'.induced.X.left]
      [IsAffine (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
        (baseMap (inertiaFixedField F) (inertiaFixedField L))) D'.induced).X.left],
    IsInducedTorus (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
        (baseMap (inertiaFixedField F) (inertiaFixedField L))) D'.induced) →
    ∀ {x : B.Apartment} {x' : B'.Apartment} {y : R.buildingData.Apartment}
      {y' : R'.buildingData.Apartment},
    (∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange
          (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)) B.S a)
        ((e : ℝ) * r)).comap (rationalExtend (inertiaFixedField F) (inertiaFixedField L) H)) →
    (∀ a : characterLattice B'.S, a ≠ 0 → ∀ r : ℝ, B'.apartment.filtration x' a r =
      (R'.buildingData.apartment.filtration y'
        (characterLattice.baseChange
          (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)) B'.S a)
        ((e : ℝ) * r)).comap (rationalExtend (inertiaFixedField F) (inertiaFixedField L) H)) →
    (∀ σ : inertiaFixedField L ≃ₐ[inertiaFixedField F] inertiaFixedField L,
      RootFunctionFamily.galoisAction (inertiaFixedField F) (inertiaFixedField L) B'.S H σ
        y'.val = y'.val) →
    ∀ {θ : H ≅ H},
    BuildingData.AutomorphismMapsPoint (F := L) R.buildingData R'.buildingData
      ((GroupScheme.baseChange
        (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L))).mapIso θ) y y' →
    ∀ {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) {n m : ℝ≥0},
    0 < n → n ≤ m → m ≤ 2 * n → MoyPrasadCongruenceRange n m →
    n ≤ (e : ℝ≥0) * r → m ≤ (e : ℝ≥0) * s →
    B'.minimalCongruentMoyPrasad hT' x' (m / e) = B'.minimalCongruentMoyPrasad hT' x' s →
    ∀ {φ : B.UnramifiedMoyPrasadHom hT x r s} {φ' : B'.UnramifiedMoyPrasadHom hT' x' r s},
    B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ →
    B'.IsMoyPrasadProductHom hT' x' hr hrs hs hWeak' φ' →
    MoyPrasadHom.Commutes (rationalPoints.map θ.hom)
      (GenericLie.map (fixedFieldIntegers F) θ.hom).toAddMonoidHom φ φ'

open Lean Meta Elab Tactic in
set_option maxHeartbeats 400000 in
/-- Proof of `RamifiedProductEquivarianceStatement` from
`BuildingData.productHom_commutes_of_tameBaseChange`, with the existence of the specified
product comparison from `moyPrasadProductExistence` and the congruence range case
`unramifiedMoyPrasadProductCongruenceRange`. Elaborating a definition abstracts its nested
instance proofs into auxiliary lemmas, so the hypotheses of the statement agree with the binder
types of the theorem only up to proof irrelevance inside reducible definitions, which the
elaborator's unifier unfolds completely. The application is therefore assigned to the goal
directly and type checked by the kernel. -/
theorem ramifiedProductEquivariance : RamifiedProductEquivarianceStatement.{u} := by
  have hex : UnramifiedMoyPrasadProductExistenceStatement.{u} :=
    (moyPrasadProductExistence unramifiedMoyPrasadOrderedFactors
      unramifiedMoyPrasadRestrictionAssembly unramifiedMoyPrasadLieGrading
      unramifiedMoyPrasadRootComparison).1
  have hcong : UnramifiedMoyPrasadProductCongruenceRangeStatement.{u} :=
    unramifiedMoyPrasadProductCongruenceRange
  intro F i₁ i₂ i₃ i₄ L i₅ i₆ i₇ i₈ i₉ i₁₀ H i₁₁ i₁₂ i₁₃ j hj e he he₀ hdeg B B' R R' hT hT' hC
    hC' hWeak hWeak' hWeakC hWeakC' E i₁₄ i₁₅ hE hc E' i₁₆ i₁₇ hE' hc' D i₁₈ i₁₉ hU D' i₂₀ i₂₁
    hU' x x' y y' hF hF' hy' θ hθ r s hr hrs hs n m hn hnm hm hrange hnr hms hwin φ φ' hφ hφ'
  run_tac withMainContext do
    let names := [`F, `i₁, `i₂, `i₃, `i₄, `L, `i₅, `i₆, `i₇, `i₈, `i₉, `i₁₀, `H, `i₁₁, `hex,
      `hcong, `i₁₂, `i₁₃, `j, `hj, `e, `he, `he₀, `hdeg, `B, `B', `R, `R', `hT, `hT', `hC, `hC',
      `hWeak, `hWeak', `hWeakC, `hWeakC', `E, `i₁₄, `i₁₅, `hE, `hc, `E', `i₁₆, `i₁₇, `hE', `hc',
      `D, `i₁₈, `i₁₉, `hU, `D', `i₂₀, `i₂₁, `hU', `x, `x', `y, `y', `hF, `hF', `hy', `θ, `hθ, `r,
      `s, `hr, `hrs, `hs, `n, `m, `hn, `hnm, `hm, `hrange, `hnr, `hms, `hwin, `φ, `φ', `hφ, `hφ']
    let args ← names.toArray.mapM fun n => return (← getLocalDeclFromUserName n).toExpr
    let c ← mkConstWithLevelParams ``BuildingData.productHom_commutes_of_tameBaseChange
    (← getMainGoal).assign (mkAppN c args)

end Tame

end Langlands.Geometry.Building.MaximalUnramified
