import Langlands.BaseChange.CyclicInductionPadicCompositeUnitMatching
import Langlands.Global.AdelicFunctoriality.CompletionIntegralBasis
import Langlands.TraceFormula.CyclicInductionUniformTraceComparison
import Langlands.TraceFormula.LocalCyclicProductCoordinates
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel
import Langlands.Global.Factors.RelativeWeilLocalEulerBridge
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.BaseChange.CyclicInductionAlgebraFactorProduct

/-! # Unit matching at unramified finite places in the global coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Correspondence Langlands.Unramified
open scoped NumberField TensorProduct FiniteExtension PlaceCompletion WithZero

universe u v w

section Canonical

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- For a finite extension of `ℚ_ℓ` with its canonical structure, the residue-normalized
absolute value is at most one exactly when the canonical norm is. -/
theorem padicField_residueNormalizedAbsoluteValue_le_one_iff (F : PadicField.{u} ℓ)
    (x : F.Carrier) :
    LocalField.residueNormalizedAbsoluteValue F.Carrier x ≤ 1 ↔ F.canonicalNorm x ≤ 1 :=
  (mem_integer_iff_residueNormalizedAbsoluteValue_le_one x).symm.trans
    (F.canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers x).symm

/-- For a finite extension of `ℚ_ℓ` with its canonical structure, the residue-normalized
absolute value is the normalized absolute value of the canonical topological data. -/
theorem padicField_residueNormalizedAbsoluteValue_toMonoidHom (F : PadicField.{u} ℓ) :
    ⇑(LocalField.residueNormalizedAbsoluteValue F.Carrier).toMonoidHom =
      fun x => F.canonicalTopologicalData.normalizedAbs x :=
  funext fun x => F.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs x

/-- A subring cut out by the canonical norm bound is the valuation ring. -/
theorem padicField_integer_eq (F : PadicField.{u} ℓ) (O : Subring F.Carrier)
    (hO : ∀ x, x ∈ O ↔ F.canonicalNorm x ≤ 1) :
    O = (ValuativeRel.valuation F.Carrier).integer :=
  Subring.ext fun x => (hO x).trans
    ((padicField_residueNormalizedAbsoluteValue_le_one_iff F x).symm.trans
      (mem_integer_iff_residueNormalizedAbsoluteValue_le_one x).symm)

/-- An integral element with an integral inverse has residue-normalized absolute value one. -/
theorem padicField_residueNormalizedAbsoluteValue_eq_one (F : PadicField.{u} ℓ)
    {x y : F.Carrier} (hx : F.canonicalNorm x ≤ 1) (hy : F.canonicalNorm y ≤ 1)
    (hxy : x * y = 1) : LocalField.residueNormalizedAbsoluteValue F.Carrier x = 1 := by
  have hx' := (padicField_residueNormalizedAbsoluteValue_le_one_iff F x).mpr hx
  have hy' := (padicField_residueNormalizedAbsoluteValue_le_one_iff F y).mpr hy
  have h : LocalField.residueNormalizedAbsoluteValue F.Carrier x *
      LocalField.residueNormalizedAbsoluteValue F.Carrier y = 1 := by
    rw [← map_mul, hxy, map_one]
  refine le_antisymm hx' ?_
  rw [← h]
  exact mul_le_of_le_one_right (AbsoluteValue.nonneg _ x) hy'

end Canonical

section Topology

variable {ℓ : ℕ} [Fact ℓ.Prime]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The composite unit matching of `areWeightedTransferMatching_padicCompositeUnit` for any
topology on the base field that agrees with the canonical one, any Borel measurable structure,
and integrality conditions phrased with the canonical norms. -/
theorem areWeightedTransferMatching_padicCompositeUnit_of_topology_eq
    (hFL : CyclicInductionFundamentalLemmaStatement.{u, v})
    (P : PadicField.{u} ℓ) (Q : PadicField.{v} ℓ)
    [tP : TopologicalSpace P.Carrier] [IsTopologicalRing P.Carrier]
    (htop : tP = P.canonicalTopologicalData.topology)
    [Algebra P.Carrier Q.Carrier] [IsScalarTower (Padic ℓ) P.Carrier Q.Carrier]
    [FiniteDimensional P.Carrier Q.Carrier]
    (hModule : @IsModuleTopology P.Carrier P.canonicalTopologicalData.topology Q.Carrier _ _
      Q.canonicalTopologicalData.topology)
    {E : Type w} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra P.Carrier E]
    {m p q : ℕ} (hm : 0 < m)
    [mG : MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) P.Carrier)]
    [bG : BorelSpace (GeneralLinear (m * ((p + 1) * q)) P.Carrier)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    (σ : E ≃ₐ[P.Carrier] E) (τ : Q.Carrier ≃ₐ[P.Carrier] Q.Carrier)
    (hσ : IsCyclicAlgebra σ ((p + 1) * q)) (hτ : IsCyclicAlgebra τ q)
    (hram : Q.canonicalTopologicalData.ramificationIndex =
      P.canonicalTopologicalData.ramificationIndex)
    (hℓ : m * (p + 1) * q < ℓ)
    (c : E ≃ₐ[P.Carrier] (Fin (p + 1) → Q.Carrier))
    (hc : @Continuous E (Fin (p + 1) → Q.Carrier) _
      (@Pi.topologicalSpace _ _ fun _ => Q.canonicalTopologicalData.topology) c)
    (hi : @Continuous (Fin (p + 1) → Q.Carrier) E
      (@Pi.topologicalSpace _ _ fun _ => Q.canonicalTopologicalData.topology) _ c.symm)
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0))
    (OE : Subring E) (hOE : ∀ y : E, y ∈ OE ↔ ∀ k, Q.canonicalNorm (c y k) ≤ 1)
    (OP : Subring P.Carrier) (hOP : ∀ x : P.Carrier, x ∈ OP ↔ P.canonicalNorm x ≤ 1)
    (b : Module.Basis (Fin ((p + 1) * q)) P.Carrier E)
    (hb : ∀ y : E, y ∈ OE ↔ ∀ i, b.repr y i ∈ OP)
    (b' : Module.Basis (Fin q) P.Carrier Q.Carrier)
    (hb' : ∀ z : Q.Carrier, Q.canonicalNorm z ≤ 1 ↔ ∀ i, b'.repr z i ∈ OP)
    (aP : P.Carrier → ℝ) (haP : ∀ x, aP x = P.canonicalTopologicalData.normalizedAbs x)
    (κ : P.Carrierˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup P.Carrier Q.Carrier)
    (e₀ e₁ : E) (hEig : σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀)
    (he₀ : e₀ ∈ OE) (he₁ : e₁ ∈ OE) (he₀₁ : e₀ * e₁ = 1)
    (μG : Measure (GeneralLinear (m * ((p + 1) * q)) P.Carrier)) [hGHaar : μG.IsHaarMeasure]
    (hμG : μG (GeneralLinearGroup.integralSubgroup (Fin (m * ((p + 1) * q))) OP :
      Set (GeneralLinear (m * ((p + 1) * q)) P.Carrier)) = 1)
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (hμH : μH (GeneralLinearGroup.integralSubgroup (Fin m) OE : Set (GeneralLinear m E)) = 1) :
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m)
      (κ.comp GeneralLinear.determinant) (algebraInductionTransferFactor aP b κ σ e₀) μG μH
      ((GeneralLinearGroup.integralSubgroup (Fin (m * ((p + 1) * q))) OP :
        Set (GeneralLinear (m * ((p + 1) * q)) P.Carrier)).indicator 1)
      ((GeneralLinearGroup.integralSubgroup (Fin m) OE : Set (GeneralLinear m E)).indicator 1) := by
  obtain rfl := bG.measurable_eq
  subst htop
  have hb₂ (y : E) := (hb y).trans (forall_congr' fun i => (hOP (b.repr y i)).trans
    (padicField_residueNormalizedAbsoluteValue_le_one_iff P (b.repr y i)).symm)
  have hb'₂ (z : Q.Carrier) := (padicField_residueNormalizedAbsoluteValue_le_one_iff Q z).trans
    ((hb' z).trans (forall_congr' fun i => (hOP (b'.repr z i)).trans
      (padicField_residueNormalizedAbsoluteValue_le_one_iff P (b'.repr z i)).symm))
  have hOE₂ (y : E) := (hOE y).trans (forall_congr' fun k =>
    (padicField_residueNormalizedAbsoluteValue_le_one_iff Q (c y k)).symm)
  have he₀₂ := padicField_residueNormalizedAbsoluteValue_eq_one Q ((hOE e₀).mp he₀ 0)
    ((hOE e₁).mp he₁ 0) (by rw [← Pi.mul_apply, ← map_mul, he₀₁, map_one, Pi.one_apply])
  obtain rfl := (funext haP).trans (padicField_residueNormalizedAbsoluteValue_toMonoidHom P).symm
  obtain rfl := padicField_integer_eq P OP hOP
  exact areWeightedTransferMatching_padicCompositeUnit hFL P Q hm σ τ hσ hτ hram hℓ c hc hi
    hshift hwrap OE hOE₂ b hb₂ b' hb'₂ κ hκ e₀ hEig he₀₂ μG hμG μH hμH

end Topology

section Place

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : Langlands.Global.FinitePlace K)

/-- In the `ℓ`-adic model of `L_w`, the canonical norm is at most one exactly on the completed
integers. -/
theorem towerPadicField_canonicalNorm_le_one_iff (q : FinitePlacesAbove L v)
    (z : q.1.adicCompletion L) :
    (towerPadicField v q.1).canonicalNorm z ≤ 1 ↔ z ∈ q.1.adicCompletionIntegers L := by
  rw [mem_adicCompletionIntegers, ← PadicField.canonicalValuation_coe, NNReal.coe_le_one]
  exact (tower_valued_isEquiv v q.1).le_one_iff_le_one.symm

set_option backward.isDefEq.respectTransparency false in
/-- The absolute value of `K_v` used by `cyclicInductionPlaceFactor` is the normalized absolute
value of the `ℓ`-adic model of `K_v`. -/
theorem cyclicInductionPlaceAbs_eq_normalizedAbs (x : v.adicCompletion K) :
    cyclicInductionPlaceAbs (.inr v) x =
      (CompletionPadic.padicField v).canonicalTopologicalData.normalizedAbs x := by
  rw [← CompletionPadic.topologicalData_eq_canonicalTopologicalData v]
  change ‖x‖ = _
  by_cases hx : x = 0
  · rw [hx, norm_zero, PadicField.TopologicalData.normalizedAbs_zero]
  · have hv : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) x ≠ 0 := (map_ne_zero _).mpr hx
    rw [NumberField.FinitePlace.norm_def,
      (CompletionPadic.topologicalData v).normalizedAbs_of_ne_zero hx,
      HeckeEulerProduct.residueCardinality_eq, PadicField.TopologicalData.ord,
      FiniteExtension.topologicalData_discreteValuation,
      neg_neg, WithZeroMulInt.toNNReal_neg_apply _ hv]
    norm_cast

variable [FiniteDimensional K L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- **Unit matching at an unramified finite place.** Let `L/K` be cyclic of degree `l` with
generator `σ`, `v` a finite place of `K` unramified in `L` whose residue characteristic exceeds
`ml`, `b` a `K`-basis of `L` whose base change to `K_v` is an integral basis of
`(K_v ⊗ L)`, `χ` a unitary Hecke character of `K` whose kernel is exactly the image of the
idele-class norm from `L` (`χ.HasNormKernel L`), and `e₀ ∈ L^×` with
`σ e₀ = (-1)^(m(l-1)) e₀` a unit at `v`. The fundamental lemma
implies that the characteristic functions of `GL_{ml}(𝒪_v)` and `GL_m(𝒪_{K_v ⊗ L})` match for
the embedding of the basis `1 ⊗ b`, the character `χ_v ∘ det` and the place factor
`cyclicInductionPlaceFactor`, with Haar measures giving these groups mass one. -/
theorem areWeightedTransferMatching_unramifiedPlaceUnit
    (hFL : CyclicInductionFundamentalLemmaStatement.{u, u})
    {m l : ℕ} (hm : 0 < m) (b : Module.Basis (Fin l) K L)
    (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (hχnorm : χ.HasNormKernel L)
    (σ : L ≃ₐ[K] L) (hσ : IsCyclicAlgebra σ l)
    (e₀ : L) (he₀ne : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ (m * (l - 1)) * e₀)
    (hunram : ∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hℓ : m * l < CompletionPadic.residuePrime v)
    (hb : ∀ y : LocalBaseChangeAlgebra K L (.inr v), y ∈ localIntegers K L v ↔
      ∀ i, (b.baseChange (placeCompletion K (.inr v))).repr y i ∈ v.adicCompletionIntegers K)
    (he₀ : (Algebra.TensorProduct.includeRight e₀ : LocalBaseChangeAlgebra K L (.inr v)) ∈
      localIntegers K L v)
    (he₀' : (Algebra.TensorProduct.includeRight e₀⁻¹ : LocalBaseChangeAlgebra K L (.inr v)) ∈
      localIntegers K L v)
    [mGv : MeasurableSpace (GeneralLinear (m * l) (placeCompletion K (.inr v)))]
    [bGv : BorelSpace (GeneralLinear (m * l) (placeCompletion K (.inr v)))]
    [MeasurableSpace (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))]
    [BorelSpace (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))]
    (μG : Measure (GeneralLinear (m * l) (placeCompletion K (.inr v)))) [hGv : μG.IsHaarMeasure]
    (hμG : μG (glUnitSet K (m * l) (.inr v)) = 1)
    (μH : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))) [μH.IsHaarMeasure]
    (hμH : μH (localUnitSet K L m (.inr v)) = 1) :
    AreWeightedTransferMatching
      (algebraRestrictionEmbedding
        (show Module.Basis (Fin l) (placeCompletion K (.inr v))
          (LocalBaseChangeAlgebra K L (.inr v)) from b.baseChange (placeCompletion K (.inr v))) m)
      ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) μG μH
      ((glUnitSet K (m * l) (.inr v)).indicator 1)
      ((localUnitSet K L m (.inr v)).indicator 1) := by
  classical
  obtain ⟨q, p, d, τ, c, hl, hτ, hc, hc', hshift, hwrap, hint⟩ :=
    exists_localCyclicProductCoordinates K L v σ l hσ
  subst hl
  let : q.1.asIdeal.LiesOver v.asIdeal := q.2
  let P := CompletionPadic.padicField v
  let Q := towerPadicField v q.1
  let E := LocalBaseChangeAlgebra K L (Sum.inr v)
  let : Algebra P.Carrier E := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : Algebra (Padic (CompletionPadic.residuePrime v)) P.Carrier := P.algebra
  let : Algebra (Padic (CompletionPadic.residuePrime v)) Q.Carrier := Q.algebra
  let : IsScalarTower (Padic (CompletionPadic.residuePrime v)) P.Carrier Q.Carrier :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hModule : @IsModuleTopology P.Carrier P.canonicalTopologicalData.topology Q.Carrier _ _
      Q.canonicalTopologicalData.topology := by
    rw [← CompletionPadic.completion_topology_eq v, ← tower_topology_eq v q.1]
    exact isModuleTopology_adicCompletion q
  have htopQ : towerTopologicalData v q.1 = Q.canonicalTopologicalData :=
    LocalFactor.PadicAbelian.topologicalData_ext (tower_topology_eq v q.1) rfl
  have hram : Q.canonicalTopologicalData.ramificationIndex =
      P.canonicalTopologicalData.ramificationIndex := by
    simpa only [htopQ, CompletionPadic.topologicalData_eq_canonicalTopologicalData v] using
      (ramificationIndex_eq_of_ramificationIdx_eq_one v q.1 (hunram q)).symm
  have hc₁ : @Continuous E (Fin (p + 1) → Q.Carrier) _
      (@Pi.topologicalSpace _ _ fun _ => Q.canonicalTopologicalData.topology) c := by
    rw [← tower_topology_eq v q.1]
    exact hc
  have hc₂ : @Continuous (Fin (p + 1) → Q.Carrier) E
      (@Pi.topologicalSpace _ _ fun _ => Q.canonicalTopologicalData.topology) _ c.symm := by
    rw [← tower_topology_eq v q.1]
    exact hc'
  let κ := cyclicInductionPlaceCharacter χ hχ (.inr v)
  obtain ⟨hgal, hgen⟩ := hσ.isGalois_and_zpowers
  let : IsGalois K L := hgal
  let : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ, eq_top_iff.mpr (fun g _ => hgen g)⟩
  have hk : κ.ker = LocalClassField.normSubgroup P.Carrier Q.Carrier := by
    ext a
    have hn := SetLike.ext_iff.mp
      (HeckeCharacter.finiteComponent_ker_eq_localNorm v q.1 hχnorm) a
    have hκ : Circle.toUnits (κ a) = χ.finiteComponent v a := Units.ext rfl
    have hinj : Function.Injective Circle.toUnits := fun _ _ h =>
      Circle.coe_injective (congrArg Units.val h)
    change κ a = 1 ↔ _
    rw [← hinj.eq_iff, hκ, map_one]
    exact hn
  obtain ⟨b₀, hb₀⟩ := exists_basis_adicCompletionIntegers v q
  let b' : Module.Basis (Fin d) P.Carrier Q.Carrier := b₀.reindex (finCongr hτ.2.1)
  let OP : Subring P.Carrier := (v.adicCompletionIntegers K).toSubring
  have hOP (x : P.Carrier) : x ∈ OP ↔ P.canonicalNorm x ≤ 1 :=
    CompletionPadic.mem_adicCompletionIntegers_iff v x
  have hb' (z : Q.Carrier) : Q.canonicalNorm z ≤ 1 ↔ ∀ i, b'.repr z i ∈ OP := by
    refine (towerPadicField_canonicalNorm_le_one_iff v q z).trans ((hb₀ z).trans ?_)
    simp only [b', Module.Basis.repr_reindex_apply]
    exact (finCongr hτ.2.1).symm.forall_congr_right.symm
  have hOE (y : E) : y ∈ localIntegers K L v ↔ ∀ k, Q.canonicalNorm (c y k) ≤ 1 := by
    rw [hint y]
    exact forall_congr' fun k => (towerPadicField_canonicalNorm_le_one_iff v q (c y k)).symm
  let eD : E := Algebra.TensorProduct.includeRight e₀
  have hEigD : localGalois K L σ (.inr v) eD = (-1) ^ (m * ((p + 1) * d - 1)) * eD := by
    change (Algebra.TensorProduct.includeRight : L →ₐ[K] E) (σ e₀) = _
    rw [hEig, map_mul, map_pow, map_neg, map_one]
  have he₀₁ : (Algebra.TensorProduct.includeRight e₀ : LocalBaseChangeAlgebra K L (.inr v)) *
      Algebra.TensorProduct.includeRight e₀⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ he₀ne, map_one]
  exact areWeightedTransferMatching_padicCompositeUnit_of_topology_eq (mG := mGv) (bG := bGv)
    (hGHaar := hGv) hFL P Q
    (CompletionPadic.completion_topology_eq v) hModule hm (localGalois K L σ (.inr v)) τ
    (isCyclicAlgebra_localGalois K L σ _ (.inr v) hσ) hτ hram
    (by simpa only [mul_assoc] using hℓ) c hc₁ hc₂ hshift hwrap (localIntegers K L v) hOE OP hOP
    (b.baseChange (placeCompletion K (.inr v))) hb b' hb'
    (cyclicInductionPlaceAbs (.inr v)) (cyclicInductionPlaceAbs_eq_normalizedAbs v)
    κ hk eD _ hEigD he₀ he₀' he₀₁ μG hμG μH hμH


/-- **Unit matching at unramified finite places from the fundamental lemma** (Henniart–Herb
§7.8, unit case). Let `L/K` be a cyclic extension of number fields of degree `l` with generator
`σ`, `v` a finite place of `K` unramified in `L` whose residue characteristic exceeds `ml`
(`m > 0`), `b` a `K`-basis of `L` such that the coordinates of `y ∈ K_v ⊗_K L` in the basis
`1 ⊗ b` are integral exactly when `y` lies in the integers `localIntegers K L v`, `χ` a unitary
Hecke character of `K` whose kernel is exactly the image of the idele-class norm from `L`
(`χ.HasNormKernel L`), and `e₀ ∈ L^×` with
`σ e₀ = (-1)^(m(l-1)) e₀` such that `1 ⊗ e₀` and `1 ⊗ e₀⁻¹` are integral. Assuming
`CyclicInductionFundamentalLemmaStatement`, for all Haar measures on `GL_{ml}(K_v)` and
`GL_m(K_v ⊗_K L)` (with any Borel measurable structures) giving `GL_{ml}(𝒪_v)` and
`GL_m(localIntegers K L v)` volume one, the characteristic functions of these subgroups
match (`AreWeightedTransferMatching`) for the restriction embedding along `1 ⊗ b`, the weight
`χ_v ∘ det` (`cyclicInductionPlaceCharacter`) and the transfer factor
`cyclicInductionPlaceFactor b χ hχ σ e₀`. -/
def CyclicInductionUnramifiedPlaceUnitMatchingStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u, u} →
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K) (m l : ℕ), 0 < m →
  ∀ (b : Module.Basis (Fin l) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    χ.HasNormKernel L →
  ∀ σ : L ≃ₐ[K] L, IsCyclicAlgebra σ l →
  ∀ e₀ : L, e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (l - 1)) * e₀ →
  (∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
  m * l < CompletionPadic.residuePrime v →
  (∀ y : LocalBaseChangeAlgebra K L (.inr v), y ∈ localIntegers K L v ↔
    ∀ i, (b.baseChange (placeCompletion K (.inr v))).repr y i ∈ v.adicCompletionIntegers K) →
  (Algebra.TensorProduct.includeRight e₀ : LocalBaseChangeAlgebra K L (.inr v)) ∈
    localIntegers K L v →
  (Algebra.TensorProduct.includeRight e₀⁻¹ : LocalBaseChangeAlgebra K L (.inr v)) ∈
    localIntegers K L v →
  ∀ [MeasurableSpace (GeneralLinear (m * l) (placeCompletion K (.inr v)))]
    [BorelSpace (GeneralLinear (m * l) (placeCompletion K (.inr v)))]
    [MeasurableSpace (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))]
    [BorelSpace (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))]
    (μG : Measure (GeneralLinear (m * l) (placeCompletion K (.inr v))))
    (μH : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))),
    μG.IsHaarMeasure → μH.IsHaarMeasure →
    μG (glUnitSet K (m * l) (.inr v)) = 1 → μH (localUnitSet K L m (.inr v)) = 1 →
    AreWeightedTransferMatching
      (algebraRestrictionEmbedding
        (show Module.Basis (Fin l) (placeCompletion K (.inr v))
          (LocalBaseChangeAlgebra K L (.inr v)) from b.baseChange (placeCompletion K (.inr v))) m)
      ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) μG μH
      ((glUnitSet K (m * l) (.inr v)).indicator 1)
      ((localUnitSet K L m (.inr v)).indicator 1)

/-- Proof of `CyclicInductionUnramifiedPlaceUnitMatchingStatement` by
`areWeightedTransferMatching_unramifiedPlaceUnit`. -/
theorem cyclicInductionUnramifiedPlaceUnitMatching :
    CyclicInductionUnramifiedPlaceUnitMatchingStatement.{u} := by
  intro hFL K L _ _ _ _ _ _ v m l hm b χ hχ hχnorm σ hσ e₀ he₀ne hEig hunram hℓ hb he₀ he₀'
    _ _ _ _ μG μH _ _ hμG hμH
  exact areWeightedTransferMatching_unramifiedPlaceUnit v hFL hm b χ hχ hχnorm σ hσ e₀ he₀ne
    hEig hunram hℓ hb he₀ he₀' μG hμG μH hμH

end Place

end Langlands.BaseChange
