import Langlands.Shimura.Unitary.HarrisClozelStableFibreMatching
import Langlands.Shimura.Unitary.HarrisClozelPlaceIntegralFibre
import Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryClassWeights
import Langlands.Shimura.Unitary.HarrisClozelGeometricComparison

/-! # Fibre classes and the global stable orbital sums

For a unit `δ` of `A` with regular unitary twisted norm `a`, the total class weight of the
norm-one twisted norm fibre of `δ` is written as the sum of the twisted orbital integrals over the
global points `Y t` of the fibre whose components at a finite set `T` of places run through
representatives of the local twisted classes and which agree with a fixed norm-one fibre point
outside `T` (`divisionFibreTotalWeight_eq_sum_twistedOrbitalIntegral`). In the same way the total
contributing Gram-class weight on the unitary side is the sum of the orbital integrals over the
points `Y' t` of `G₀(𝔸_ℚ)` built from representatives of the local stable conjugacy classes
(`unitaryContributingTotalWeight_eq_sum_orbitalIntegral`). Combined with the global stable
matching `divisionUnitaryStableOrbital_matching`, local stable matching at the places of `T`
gives the comparison of the two total weights
(`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight`). -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct NNReal ENNReal CategoryTheory.MonObj CompactlySupported
open Langlands.Shimura.KottwitzLocal

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Carrying a right-invariant measure along an equality of subgroups keeps right invariance. -/
local instance instIsMulRightInvariantTransportOrbitSubgroupMeasure'' {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m0 : Measure H)
    [m0.IsMulRightInvariant] : (transportOrbitSubgroupMeasure h m0).IsMulRightInvariant :=
  transportOrbitSubgroupMeasure_isMulRightInvariant h m0

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Two maps into subgroups `H₁`, `H₂` with the same underlying values carry a measure to the
same measure on a subgroup `Z` equal to both, after transport along the equalities. -/
theorem transportOrbitSubgroupMeasure_map_eq {X : Type*} [MeasurableSpace X]
    {Z H₁ H₂ : Subgroup G} (h₁ : Z = H₁) (h₂ : Z = H₂) (ψ₁ : X → H₁) (ψ₂ : X → H₂)
    (hψ : ∀ c, (ψ₁ c : G) = ψ₂ c) (m : Measure X) :
    transportOrbitSubgroupMeasure h₁ (Measure.map ψ₁ m) =
      transportOrbitSubgroupMeasure h₂ (Measure.map ψ₂ m) := by
  subst h₁ h₂
  have : ψ₁ = ψ₂ := funext fun c => Subtype.ext (hψ c)
  subst this
  rfl

/-- **Twisted orbital integrals at twisted conjugate points.** Let `z = g⁻¹ x θ(g)` with the same
closed twisted centralizer as `x`, `g` commuting with that centralizer. For a quotient measure
`ν` compatible with `μG` and a Haar measure `μC` on the centralizer of `x`, and a quotient measure
`νz` compatible with `μG` and the transport of `μC` to the centralizer of `z`, the twisted orbital
integrals of any `f` at `z` and at `x` agree. -/
theorem twistedOrbitalIntegral_eq_of_twistedConj_eq (θ : G →* G) {x g z : G}
    (hz : twistedConj θ g x = z)
    (hC : twistedCentralizer θ z = twistedCentralizer θ x)
    (hcomm : ∀ c ∈ twistedCentralizer θ x, g⁻¹ * c * g = c)
    (hclosed : IsClosed (twistedCentralizer θ x : Set G))
    (μG : Measure G) [μG.IsMulLeftInvariant]
    (μC : Measure (twistedCentralizer θ x)) [μC.IsHaarMeasure] [μC.Regular]
    [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x)))
    (hν : IsCompatible (twistedCentralizer θ x) μG μC ν)
    (μz : Measure (twistedCentralizer θ z)) [μz.IsMulRightInvariant]
    (hμz : μz = transportOrbitSubgroupMeasure hC μC)
    (νz : Measure (LeftQuotient (twistedCentralizer θ z)))
    (hνz : IsCompatible (twistedCentralizer θ z) μG μz νz) (f : G → ℂ) :
    twistedOrbitalIntegral θ z νz f = twistedOrbitalIntegral θ x ν f := by
  subst hz hμz
  have : (transportOrbitSubgroupMeasure hC μC).IsHaarMeasure :=
    transportOrbitSubgroupMeasure_isHaarMeasure hC μC
  have : (transportOrbitSubgroupMeasure hC μC).Regular :=
    transportOrbitSubgroupMeasure_regular hC μC
  have hclosed' : IsClosed (twistedCentralizer θ (twistedConj θ g x) : Set G) := hC ▸ hclosed
  let : BorelSpace (twistedCentralizer θ (twistedConj θ g x)) :=
    Subtype.borelSpace (· ∈ twistedCentralizer θ (twistedConj θ g x))
  have h₂ := isCompatible_transportOrbitMeasures hC μG μC ν hν
  have heq := IsCompatible.eq_smul_of_subgroup_smul hclosed' hνz h₂ (c := 1)
    (by rw [one_smul])
  rw [one_smul] at heq
  rw [heq]
  exact twistedOrbitalIntegral_twistedConj_eq_of_commute θ x g hC hcomm hclosed μG μC ν hν f

end Generic

section Families

variable {K : Type} [Field K] [NumberField K]
  {G : GroupScheme (AlgebraicGeometry.Spec (CommRingCat.of K))}

/-- A family `Y` of adelic points, indexed by the choices `t` of an index `t v : Fin (n v)` at
each place `v` of the finite set `T`, is a *place representative family* for the local points
`rep v j` and the adelic point `y₀` when the component of `Y t` at each `v ∈ T` is
`rep v (t v)` and the components of `Y t` at the places outside `T` are those of `y₀`. -/
def IsPlaceRepresentativeFamily (T : Finset (Place K)) {n : T → ℕ}
    (rep : ∀ v : T, Fin (n v) → PlaceGroupPoints K G v) (y₀ : AdelicGroupPoints K G)
    (Y : (∀ v : T, Fin (n v)) → AdelicGroupPoints K G) : Prop :=
  (∀ t (v : T), atPlace K G v (Y t) = rep v (t v)) ∧
    ∀ t, ∀ i ∉ T, atPlace K G i (Y t) = atPlace K G i y₀

end Families

/-- In a commutative group isomorphic to a real vector space, every element is `r⁻¹ r⁻¹` for some
`r`. -/
theorem exists_inv_mul_inv_eq_of_logCoordinates {Z : Type*} [CommGroup Z] {I : Type*}
    (l : Z ≃* Multiplicative (I → ℝ)) (u : Z) : ∃ r : Z, r⁻¹ * r⁻¹ = u := by
  refine ⟨l.symm (Multiplicative.ofAdd (-((1 / 2 : ℝ) • Multiplicative.toAdd (l u)))), ?_⟩
  apply l.injective
  rw [_root_.map_mul, _root_.map_inv, MulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, neg_neg]
  rw [← add_smul, add_halves, one_smul]

/-- Applying `x ↦ τ(x)⁻¹` twice to a unit gives the unit back. -/
theorem inverseUnits_inverseUnits_apply {k B : Type*} [CommRing k] [Ring B] [Algebra k B]
    (τ : AlgebraInvolution k B) (u : Bˣ) : τ.inverseUnits (τ.inverseUnits u) = u := by
  change τ.units ((τ.units u⁻¹)⁻¹) = u
  rw [← units_inv, inv_inv, units_units]

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D
local notation "AG" => AdelicGroupPoints F Gd
local notation "AQ" => AdelicGroupPoints ℚ GQ
local notation "Nd" => normOneSubgroup F Gd
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "θQ" => divisionRationalAdelicTwist D
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "rcoord" =>
  FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ))
local notation "Ψ" => divisionRationalAdelicUnits (E := E) (F := F) (A := A)
local notation "s" => D.involution.baseChange (Adeles E)
local notation "θc" => divisionAdelicInvolutionContinuous D

section Rational

/-- The local twist is an involution. -/
theorem divisionRationalLocalTwist_involutive (v : Place ℚ) (y : PlaceGroupPoints ℚ GQ v) :
    divisionRationalLocalTwist D v (divisionRationalLocalTwist D v y) = y := by
  apply (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).injective
  rw [affinePointsEquiv_divisionRationalLocalTwist, affinePointsEquiv_divisionRationalLocalTwist,
    inverseUnits_inverseUnits_apply]

/-- The component at `v` of a twisted conjugate is the local twisted conjugate of the
components. -/
theorem atPlace_twistedConj_divisionRationalAdelicTwist (v : Place ℚ) (g z : AQ) :
    atPlace ℚ GQ v (twistedConj θQ g z) =
      twistedConj (divisionRationalLocalTwist D v) (atPlace ℚ GQ v g) (atPlace ℚ GQ v z) := by
  rw [twistedConj_apply, twistedConj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv,
    atPlace_divisionRationalAdelicTwist]

/-- Local twisted conjugation by `g` conjugates the twisted norm `z θ_v(z)` by `g`. -/
theorem twistedConj_mul_divisionRationalLocalTwist (v : Place ℚ)
    (g z : PlaceGroupPoints ℚ GQ v) :
    twistedConj (divisionRationalLocalTwist D v) g z *
        divisionRationalLocalTwist D v (twistedConj (divisionRationalLocalTwist D v) g z) =
      g⁻¹ * (z * divisionRationalLocalTwist D v z) * g := by
  rw [twistedConj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv,
    divisionRationalLocalTwist_involutive]
  group

/-- **Integral twisted conjugators at a place with the integral fibre conditions.** Let `q` be a
finite place where the integral fibre conditions hold for `a`, `y₀` a point of the local fibre of
`1 ⊗ a` in the good level, `z` any point of the local fibre and `g` a point with
`g⁻¹ z θ_q(g)` in the good level. Then `g⁻¹ z θ_q(g) = u⁻¹ y₀ θ_q(u)` for some `u` in the good
level. -/
theorem exists_mem_divisionGoodLevels_twistedConj_eq {a : Aˣ} {q : Global.FinitePlace ℚ}
    (hq : IsPlaceIntegralFibre D a q) {y₀ z g : PlaceGroupPoints ℚ GQ (.inr q)}
    (hy₀ : y₀ ∈ placeTwistedFibre D a (.inr q)) (hy₀K : y₀ ∈ divisionGoodLevels D (.inr q))
    (hz : z ∈ placeTwistedFibre D a (.inr q))
    (hg : twistedConj (divisionRationalLocalTwist D (.inr q)) g z ∈
      divisionGoodLevels D (.inr q)) :
    ∃ u ∈ divisionGoodLevels D (.inr q),
      twistedConj (divisionRationalLocalTwist D (.inr q)) u y₀ =
        twistedConj (divisionRationalLocalTwist D (.inr q)) g z := by
  obtain ⟨⟨-, hcos⟩, hPA, -⟩ := hq
  have hθK : ∀ k ∈ divisionGoodLevels D (.inr q),
      divisionRationalLocalTwist D (.inr q) k ∈ divisionGoodLevels D (.inr q) :=
    fun k hk => divisionRationalLocalTwist_mem_divisionGoodLevels D _ hk
  have hzf : z * divisionRationalLocalTwist D (.inr q) z =
      divisionRationalLocalPoint D (.inr q) a := hz
  have hN := (divisionGoodLevels D (.inr q)).mul_mem hg (hθK _ hg)
  rw [twistedConj_mul_divisionRationalLocalTwist, hzf] at hN
  obtain ⟨c, hc, k, hk, rfl⟩ := hcos g hN
  have hc' : c⁻¹ * divisionRationalLocalPoint D (.inr q) a * c =
      divisionRationalLocalPoint D (.inr q) a := hc
  have hwf : twistedConj (divisionRationalLocalTwist D (.inr q)) c z ∈
      placeTwistedFibre D a (.inr q) := by
    change _ * divisionRationalLocalTwist D (.inr q) _ = _
    rw [twistedConj_mul_divisionRationalLocalTwist, hzf, hc']
  have hw : twistedConj (divisionRationalLocalTwist D (.inr q)) (c * k) z =
      twistedConj (divisionRationalLocalTwist D (.inr q)) k
        (twistedConj (divisionRationalLocalTwist D (.inr q)) c z) :=
    (twistedConj_mul _ _ _ _).symm
  have hwK : twistedConj (divisionRationalLocalTwist D (.inr q)) c z ∈
      divisionGoodLevels D (.inr q) := by
    have h' : twistedConj (divisionRationalLocalTwist D (.inr q)) c z =
        twistedConj (divisionRationalLocalTwist D (.inr q)) k⁻¹
          (twistedConj (divisionRationalLocalTwist D (.inr q)) (c * k) z) := by
      rw [twistedConj_mul, mul_inv_cancel_right]
    rw [h', twistedConj_apply]
    exact (divisionGoodLevels D (.inr q)).mul_mem
      ((divisionGoodLevels D (.inr q)).mul_mem
        ((divisionGoodLevels D (.inr q)).inv_mem ((divisionGoodLevels D (.inr q)).inv_mem hk)) hg)
      (hθK _ ((divisionGoodLevels D (.inr q)).inv_mem hk))
  obtain ⟨l, hl, hle⟩ := hPA y₀ hy₀ _ hwf hy₀K hwK
  refine ⟨l * k, (divisionGoodLevels D (.inr q)).mul_mem hl hk, ?_⟩
  rw [hw, ← twistedConj_mul, twistedConj_apply (divisionRationalLocalTwist D (.inr q)) l y₀, hle]

/-- **Gluing local twisted conjugators.** Let `T` contain the infinite place and the finite places
where the integral fibre conditions fail for `a`, `y₀` a point of the global fibre of `1 ⊗ a`
in the good levels outside `T`, and `Y t` the global points with components the local
representatives `rD v (t v)` at `v ∈ T` and `y₀` outside `T`. If `z` is on the global fibre and
some twisted conjugate `g⁻¹ z θ(g)` of `z` lies in the good levels outside `T`, then `z` is a
twisted conjugate of some `Y t`. -/
theorem exists_twistedConj_eq_of_atPlace_mem {a : Aˣ} (T : Finset (Place ℚ))
    (hT : ∀ w, (.inl w : Place ℚ) ∈ T)
    (hint : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ T → IsPlaceIntegralFibre D a q)
    {y₀ : AQ} (hy₀ : y₀ * θQ y₀ = divisionRationalAdelicPoint D a)
    (hy₀K : ∀ i ∉ T, atPlace ℚ GQ i y₀ ∈ divisionGoodLevels D i)
    (rD : ∀ v : T, ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D a v))
    (Y : (∀ v : T, Fin (rD v).count) → AQ)
    (hY : IsPlaceRepresentativeFamily T
      (fun v j => ((rD v).rep j : PlaceGroupPoints ℚ GQ v)) y₀ Y)
    {z : AQ} (hz : z * θQ z = divisionRationalAdelicPoint D a) (g : AQ)
    (hg : ∀ i ∉ T, atPlace ℚ GQ i (twistedConj θQ g z) ∈ divisionGoodLevels D i) :
    ∃ t, ∃ H : AQ, twistedConj θQ H (Y t) = z := by
  classical
  have hcov : ∀ v : T, ∃ j : Fin (rD v).count, ∃ h : PlaceGroupPoints ℚ GQ v,
      twistedConj (divisionRationalLocalTwist D v) h ((rD v).rep j : PlaceGroupPoints ℚ GQ v) =
        atPlace ℚ GQ v z := fun v => by
    obtain ⟨j, h, -, hh⟩ := (rD v).covers
      ⟨atPlace ℚ GQ v z, atPlace_mul_divisionRationalLocalTwist D hz v⟩
    exact ⟨j, h, hh⟩
  choose t h ht using hcov
  have hout : ∀ i, i ∉ T → ∃ u ∈ divisionGoodLevels D i,
      twistedConj (divisionRationalLocalTwist D i) u (atPlace ℚ GQ i y₀) =
        atPlace ℚ GQ i (twistedConj θQ g z) := by
    intro i hi
    rcases i with w | q
    · exact absurd (hT w) hi
    have hgi := hg _ hi
    rw [atPlace_twistedConj_divisionRationalAdelicTwist] at hgi ⊢
    exact exists_mem_divisionGoodLevels_twistedConj_eq D (hint q hi)
      (atPlace_mul_divisionRationalLocalTwist D hy₀ _) (hy₀K _ hi)
      (atPlace_mul_divisionRationalLocalTwist D hz _) hgi
  choose u hu hu' using hout
  let fam : ∀ i, PlaceGroupPoints ℚ GQ i := fun i =>
    if hi : i ∈ T then h ⟨i, hi⟩ * atPlace ℚ GQ i g else u i hi
  let K' : ∀ i, Subgroup (PlaceGroupPoints ℚ GQ i) := fun i =>
    if i ∈ T then ⊤ else divisionGoodLevels D i
  have hK' : IsUniformlyIntegral ℚ GQ K' :=
    (isUniformlyIntegral_divisionGoodLevels D).of_eventuallyEq
      ((T.eventually_cofinite_notMem).mono fun i hi => by simp [K', hi])
  have hmem : ∀ i, fam i ∈ K' i := by
    intro i
    by_cases hi : i ∈ T
    · simp [K', hi]
    · simpa [K', fam, hi] using hu i hi
  have hfam : IsAdelicFamily ℚ GQ fam := hK'.isAdelicFamily (fun i => ⟨fam i, hmem i⟩)
  have hU : twistedConj θQ (glue ℚ GQ fam hfam) (Y t) = twistedConj θQ g z := by
    apply ext_atPlace
    intro i
    rw [atPlace_twistedConj_divisionRationalAdelicTwist,
      atPlace_twistedConj_divisionRationalAdelicTwist, atPlace_glue]
    by_cases hi : i ∈ T
    · simp only [fam, hi, dite_true]
      rw [hY.1 t ⟨i, hi⟩, ← twistedConj_mul, ht ⟨i, hi⟩]
    · simp only [fam, hi, dite_false]
      rw [hY.2 t i hi, hu' i hi, atPlace_twistedConj_divisionRationalAdelicTwist]
  refine ⟨t, glue ℚ GQ fam hfam * g⁻¹, ?_⟩
  rw [← twistedConj_mul, hU, twistedConj_mul, mul_inv_cancel, twistedConj_one]

/-- **Distinct indices give non-conjugate points.** If `Y t` and `Y t'` have components the local
representatives `rD v (t v)`, `rD v (t' v)` at every `v ∈ T` and are twisted conjugate in
`G_ℚ(𝔸_ℚ)`, then `t = t'`. -/
theorem eq_of_twistedConj_eq_conjugacyRepresentatives {a : Aˣ} (T : Finset (Place ℚ))
    (rD : ∀ v : T, ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D a v))
    (Y : (∀ v : T, Fin (rD v).count) → AQ)
    (hYT : ∀ t (v : T), atPlace ℚ GQ v (Y t) = ((rD v).rep (t v) : PlaceGroupPoints ℚ GQ v))
    {t t' : ∀ v : T, Fin (rD v).count} (H : AQ) (h : twistedConj θQ H (Y t) = Y t') :
    t = t' := by
  funext v
  apply (rD v).distinct
  refine ⟨atPlace ℚ GQ v H, Subgroup.mem_top _, ?_⟩
  have h' := congrArg (atPlace ℚ GQ v) h
  rw [atPlace_twistedConj_divisionRationalAdelicTwist, hYT, hYT] at h'
  exact h'

end Rational

section Division

open Langlands.ClassFieldTheory.Global Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus

local notation "eQ" => divisionRationalAdelicEquiv D
local notation "A₀" => intrinsicSubgroup F (canonicalTorus F Gd)

/-- In the real-base tensor coordinates, twisted conjugation by the adelic involution is twisted
conjugation by the extended inverse involution. -/
theorem coord_twistedConj_divisionAdelicInvolution (g x : AG) :
    coord (twistedConj θ g x) = twistedConj (s).inverseUnits (coord g) (coord x) := by
  have ht : coord (θ g) = (s).inverseUnits (coord g) :=
    divisionAdelicTensorUnitsEquiv_involution D g
  rw [twistedConj_apply, twistedConj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv, ht]

/-- The comparison `G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)` carries twisted conjugates to twisted conjugates. -/
theorem divisionRationalAdelicEquiv_twistedConj (g x : AG) :
    eQ (twistedConj θ g x) = twistedConj θQ (eQ g) (eQ x) := by
  rw [twistedConj_apply, twistedConj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv]
  exact congrArg ((eQ g)⁻¹ * eQ x * ·) (divisionRationalAdelicEquiv_involution D g)

/-- A point of `G_d(𝔸_F)` whose image `y` in `G_ℚ(𝔸_ℚ)` satisfies `y θ(y) = 1 ⊗ a`, for the
twisted norm `a` of `δ`, lies on the twisted norm fibre of `δ`. -/
theorem twistedNorm_coord_of_mul_divisionRationalAdelicTwist (δ : Aˣ) (x : AG)
    (h : eQ x * θQ (eQ x) = divisionRationalAdelicPoint D (D.involution.twistedNorm δ)) :
    (s).twistedNorm (coord x) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) := by
  have h' := congrArg (fun y => Ψ (rcoord y)) h
  simp only at h'
  rw [_root_.map_mul, _root_.map_mul, rcoord_divisionRationalAdelicTwist,
    divisionRationalAdelicUnits_inverseUnits, divisionRationalAdelicUnits_rcoord,
    divisionRationalAdelicUnits_rcoord_adelicPoint] at h'
  rw [twistedNorm_baseChange]
  exact h'

omit [NumberField.IsTotallyComplex F] in
/-- Every element of the positive split centre is `r⁻¹ r⁻¹` for some `r` in it. -/
theorem exists_positiveCentre_inv_mul_inv_eq (u : A₀) : ∃ r : A₀, r⁻¹ * r⁻¹ = u := by
  have hT : IsSplitTorus (canonicalTorus F Gd).toGrp :=
    (isSplitComponent_canonicalComponent F Gd).1.1.1
  let : Fintype hT.choose := @Fintype.ofFinite _ hT.choose_spec.1
  exact exists_inv_mul_inv_eq_of_logCoordinates
    (positiveLogCoordinateEquiv F _ hT.choose (Classical.choice hT.choose_spec.2)).toMulEquiv u

/-- **Norm-one representatives up to a central twisted conjugation.** Every point `w` of
`G_d(𝔸_F)` is `g⁻¹ x θ(g)` for a norm-one point `x` and a central `g`; then `x` has the same
twisted norm coordinates as `w`. -/
theorem exists_central_twistedConj_normOne (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (w : AG) :
    ∃ x : Nd, (s).twistedNorm (coord x.val) = (s).twistedNorm (coord w) ∧
      ∃ g : AG, (∀ h : AG, g * h = h * g) ∧ twistedConj θ g x.val = w := by
  let d := intrinsicNormOneDecomposition F Gd hG
  obtain ⟨⟨u, m⟩, rfl⟩ := d.surjective w
  obtain ⟨r, hr⟩ := exists_positiveCentre_inv_mul_inv_eq u
  have hcent : ∀ h : AG, d (r, 1) * h = h * d (r, 1) := by
    intro h
    obtain ⟨⟨b, k⟩, rfl⟩ := d.surjective h
    rw [← _root_.map_mul, ← _root_.map_mul]
    congr 1
    refine Prod.ext ?_ ?_
    · exact mul_comm r b
    · change 1 * k = k * 1
      rw [one_mul, mul_one]
  have hm : m.val = d (1, m) := by
    rw [intrinsicNormOneDecomposition_apply, _root_.map_one, one_mul]
  have hθ : θ (d (r, 1)) = d (r⁻¹, θN 1) :=
    divisionAdelicInvolution_intrinsicNormOneDecomposition D hdiv hG (r, 1)
  have hconj : twistedConj θ (d (r, 1)) m.val = d (u, m) := by
    rw [hm, twistedConj_apply, hθ, _root_.map_one, ← _root_.map_inv, ← _root_.map_mul,
      ← _root_.map_mul]
    congr 1
    refine Prod.ext ?_ ?_
    · change r⁻¹ * 1 * r⁻¹ = u
      rw [mul_one, hr]
    · change 1⁻¹ * m * 1 = m
      rw [inv_one, one_mul, mul_one]
  refine ⟨m, ?_, d (r, 1), hcent, hconj⟩
  have hc : ∀ y, coord (d (r, 1)) * y = y * coord (d (r, 1)) := by
    intro y
    obtain ⟨z, rfl⟩ := (coord).surjective y
    rw [← _root_.map_mul, ← _root_.map_mul, hcent]
  rw [← hconj, coord_twistedConj_divisionAdelicInvolution, (s).twistedNorm_twistedConj, mul_assoc,
    ← hc, inv_mul_cancel_left]

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

/-- The division centralizer measure at `x` is the image of `m` under a map with values
`c ↦ e(c)` in `G_ℚ(𝔸_ℚ)`. -/
theorem exists_divisionRationalFibreCentralizerMeasure_eq_map (hG : IsConnectedReductive Gd)
    (m : Measure (divisionNormOneFibreCentralizer D δ)) (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    ∃ ψ : divisionNormOneFibreCentralizer D δ → twistedCentralizer θQ (eQ x.val),
      (∀ c, (ψ c : AQ) = eQ ((c : Nd) : AG)) ∧
        divisionRationalFibreCentralizerMeasure D δ hG x hx m = Measure.map ψ m := by
  let hdA := isDivision_of_divisionRing D
  let hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx
  let Te := twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
    (divisionRationalAdelicEquiv_involution D) x.val
  let Dn := divisionNormOneCentralizerEquiv D hdA hG x
  let T := fun z : divisionNormOneFibreCentralizer D δ =>
    (⟨(z : Nd), by rw [hC]; exact z.2⟩ : twistedCentralizer θN x)
  refine ⟨fun z => Te (Dn (T z)), fun c => ?_, ?_⟩
  · rw [twistedCentralizerEquiv_apply_coe (divisionRationalAdelicEquiv D) θ θQ
      (divisionRationalAdelicEquiv_involution D) x.val,
      divisionNormOneCentralizerEquiv_val D hdA hG x]
  · have hDn : Continuous Dn := by
      refine continuous_induced_rng.2 ?_
      have h : (Subtype.val ∘ Dn) = fun c : twistedCentralizer θN x => c.1.1 :=
        funext fun c => divisionNormOneCentralizerEquiv_val D hdA hG x c
      rw [h]
      exact continuous_subtype_val.comp continuous_subtype_val
    have hT : Continuous T := continuous_induced_rng.2 continuous_subtype_val
    have hTe : Continuous Te := Te.continuous
    change Measure.map Te (Measure.map Dn (transportOrbitSubgroupMeasure hC m)) = _
    rw [transportOrbitSubgroupMeasure_eq_map hC m]
    change Measure.map Te (Measure.map Dn (Measure.map T m)) = _
    rw [Measure.map_map hDn.measurable hT.measurable,
      Measure.map_map hTe.measurable (hDn.comp hT).measurable]
    rfl

/-- **The division centralizer measures agree on a common centralizer.** For two points `x`, `x'`
of the twisted norm fibre whose images have twisted centralizers equal to a subgroup `Z`, the
division centralizer measures built from the same `m` agree after transport to `Z`. -/
theorem transport_divisionRationalFibreCentralizerMeasure_eq (hG : IsConnectedReductive Gd)
    (m : Measure (divisionNormOneFibreCentralizer D δ)) {x x' : Nd}
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (hx' : (s).twistedNorm (coord x'.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    {Z : Subgroup AQ} (h : Z = twistedCentralizer θQ (eQ x.val))
    (h' : Z = twistedCentralizer θQ (eQ x'.val)) :
    transportOrbitSubgroupMeasure h (divisionRationalFibreCentralizerMeasure D δ hG x hx m) =
      transportOrbitSubgroupMeasure h'
        (divisionRationalFibreCentralizerMeasure D δ hG x' hx' m) := by
  obtain ⟨ψ, hψ, hm⟩ := exists_divisionRationalFibreCentralizerMeasure_eq_map D δ hG m x hx
  obtain ⟨ψ', hψ', hm'⟩ := exists_divisionRationalFibreCentralizerMeasure_eq_map D δ hG m x' hx'
  rw [hm, hm']
  exact transportOrbitSubgroupMeasure_map_eq h h' ψ ψ' (fun c => (hψ c).trans (hψ' c).symm) m

open Classical in
/-- **The total class weight of a fibre as a finite sum of rational twisted orbital integrals.**
Let `δ ∈ Aˣ` have regular unitary twisted norm `a`, `μF` a regular right-invariant Haar measure
on the common fibre centralizer `C_δ`, `νF` a quotient measure compatible with Haar measure on
`N_d` and `μF`, and suppose every norm-one point of the twisted norm fibre of `δ` has a closed
twisted orbit. Let `x₀` be a norm-one point of the fibre, `T` a finite set of places of `ℚ`
containing the infinite place such that outside `T` the integral fibre conditions hold for `a`
and the components of `e(x₀)` lie in the good levels, and let `φ ∘ e⁻¹` be a restricted tensor
product over `T` of local functions `φT` and the indicators of the good levels. Let `rD v`
represent the twisted classes of the local fibre of `1 ⊗ a` at `v ∈ T`, `Y t` points of the
global fibre with components `rD v (t v)` at `v ∈ T` and those of `e(x₀)` outside `T`, and
`ν t` quotient measures compatible with Haar measure on `G_ℚ(𝔸_ℚ)` and the division centralizer
measure of `x₀` carried to the (equal) twisted centralizer of `Y t`. Then the total class weight
of the canonical norm-one average of `φ` is `2^r · c · Σ_t TO_{Y t}(φ ∘ e⁻¹)`, with `r` the
positive centre rank and `c` the Haar scalar of the restriction of scalars. -/
theorem divisionFibreTotalWeight_eq_sum_twistedOrbitalIntegral
    [(haar : Measure AQ).IsMulRightInvariant]
    (hG : IsConnectedReductive Gd) (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : IsCompatible (divisionNormOneFibreCentralizer D δ) (haar : Measure Nd) μF νF)
    (φ : C_c(AG, ℂ))
    (hcl : ∀ x : Nd,
      (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) →
        IsClosed (TwistedOrbit θc x.val))
    (x₀ : Nd)
    (hx₀ : (s).twistedNorm (coord x₀.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (T : Finset (Place ℚ)) (hT : ∀ w, (.inl w : Place ℚ) ∈ T)
    (hint : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ T →
      IsPlaceIntegralFibre D (D.involution.twistedNorm δ) q)
    (hx₀K : ∀ i ∉ T, atPlace ℚ GQ i (eQ x₀.val) ∈ divisionGoodLevels D i)
    (φT : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ)
    (hφ : IsAdelicFactorization ℚ T φT (divisionGoodLevels D) (φ ∘ (eQ).symm))
    (rD : ∀ v : T, ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D (D.involution.twistedNorm δ) v))
    (Y : (∀ v : T, Fin (rD v).count) → AQ)
    (hY : IsPlaceRepresentativeFamily T
      (fun v j => ((rD v).rep j : PlaceGroupPoints ℚ GQ v)) (eQ x₀.val) Y)
    (hYfib : ∀ t, Y t * θQ (Y t) = divisionRationalAdelicPoint D (D.involution.twistedNorm δ))
    (ν : ∀ t, Measure (LeftQuotient (twistedCentralizer θQ (Y t))))
    (hν : ∀ t, IsCompatible _ (haar : Measure AQ) (transportOrbitSubgroupMeasure
      (twistedCentralizer_divisionRationalAdelicTwist_eq D ha hreg.out (hYfib t)
        (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x₀.val hx₀))
      (divisionRationalFibreCentralizerMeasure D δ hG x₀ hx₀ μF)) (ν t)) :
    divisionFibreTotalWeight D δ νF (canonicalNormOneTest F Gd hG φ) =
      (2 : ℂ) ^ divisionPositiveCentreRank F A * (divisionRationalHaarScalar D : ℂ) *
        ∑ t, twistedOrbitalIntegral θQ (Y t) (ν t) (φ ∘ (eQ).symm) := by
  have hdiv := isDivision_of_divisionRing D
  have hy₀ := divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x₀.val hx₀
  have hclQ : ∀ y : AQ, IsClosed (twistedCentralizer θQ y : Set AQ) := fun y =>
    isClosed_eq ((continuous_inv.mul continuous_const).mul
      (continuous_divisionRationalAdelicTwist D)) continuous_const
  -- every `Y t` is a central twisted conjugate of the image of a norm-one fibre point
  have hA : ∀ t, ∃ x : Nd,
      (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) ∧
        ∃ c : AQ, (∀ h : AQ, c * h = h * c) ∧ twistedConj θQ c (eQ x.val) = Y t := by
    intro t
    have hw := twistedNorm_coord_of_mul_divisionRationalAdelicTwist D δ ((eQ).symm (Y t))
      (by rw [ContinuousMulEquiv.apply_symm_apply]; exact hYfib t)
    obtain ⟨x, hx, g, hg, hgx⟩ := exists_central_twistedConj_normOne D hdiv hG ((eQ).symm (Y t))
    refine ⟨x, hx.trans hw, eQ g, fun h => ?_, ?_⟩
    · obtain ⟨h, rfl⟩ := (eQ).surjective h
      rw [← _root_.map_mul, ← _root_.map_mul, hg]
    · rw [← divisionRationalAdelicEquiv_twistedConj, hgx, ContinuousMulEquiv.apply_symm_apply]
  choose xt hxt ct hct hctY using hA
  have hyt : ∀ t, eQ (xt t).val * θQ (eQ (xt t).val) =
      divisionRationalAdelicPoint D (D.involution.twistedNorm δ) := fun t =>
    divisionRationalAdelicEquiv_mul_twist_of_fibre D δ _ (hxt t)
  choose νQ hνQ using fun t => compatibleMeasureExists _ (hclQ (eQ (xt t).val))
    (haar : Measure AQ) (divisionRationalFibreCentralizerMeasure D δ hG (xt t) (hxt t) μF)
  -- the orbital integral at `Y t` is the one at the image of `xt t`
  have hTO : ∀ t, twistedOrbitalIntegral θQ (Y t) (ν t) (φ ∘ (eQ).symm) =
      twistedOrbitalIntegral θQ (eQ (xt t).val) (νQ t) (φ ∘ (eQ).symm) := by
    intro t
    have hC := twistedCentralizer_divisionRationalAdelicTwist_eq D ha hreg.out (hYfib t) (hyt t)
    exact twistedOrbitalIntegral_eq_of_twistedConj_eq θQ (hctY t) hC
      (fun c _ => by rw [mul_assoc, ← hct t c, inv_mul_cancel_left]) (hclQ _) haar
      (divisionRationalFibreCentralizerMeasure D δ hG (xt t) (hxt t) μF) (νQ t) (hνQ t) _
      (transport_divisionRationalFibreCentralizerMeasure_eq D δ hG μF hx₀ (hxt t) _ hC)
      (ν t) (hν t) _
  -- the weight of the class of `xt t`
  have hW : ∀ t, divisionNormOneFibreClassWeight D δ νF (canonicalNormOneTest F Gd hG φ)
      (divisionNormOneFibreClass D δ (xt t) (hxt t)) =
        (2 : ℂ) ^ divisionPositiveCentreRank F A * (divisionRationalHaarScalar D : ℂ) *
          twistedOrbitalIntegral θQ (eQ (xt t).val) (νQ t) (φ ∘ (eQ).symm) := fun t =>
    divisionNormOneFibreClassWeight_eq_rational D δ hG μF νF hνF φ (xt t) (hxt t)
      (hcl _ (hxt t)) (νQ t) (hνQ t)
  -- distinct indices give distinct classes
  have hinj : ∀ t t', divisionNormOneFibreClass D δ (xt t) (hxt t) =
      divisionNormOneFibreClass D δ (xt t') (hxt t') → t = t' := by
    intro t t' h
    obtain ⟨m, hm⟩ := (divisionNormOneFibreClass_eq_iff D δ hdiv hG _ _ (hxt t) (hxt t')).mp h
    apply eq_of_twistedConj_eq_conjugacyRepresentatives D T rD Y hY.1
      ((ct t)⁻¹ * eQ m.val * ct t')
    rw [← hctY t, ← hctY t', twistedConj_mul,
      show ct t * ((ct t)⁻¹ * eQ m.val * ct t') = eQ m.val * ct t' by group,
      ← twistedConj_mul, ← divisionRationalAdelicEquiv_twistedConj, ← hm]
    rfl
  -- every class of nonzero weight is the class of some `xt t`
  have hsupp : (Function.support fun q =>
      divisionNormOneFibreClassWeight D δ νF (canonicalNormOneTest F Gd hG φ) q) ⊆
        ↑(Finset.univ.image fun t => divisionNormOneFibreClass D δ (xt t) (hxt t)) := by
    intro q hq
    have hex : ∃ x : Nd, ∃ hx : (s).twistedNorm (coord x.val) =
        (s).twistedNorm (baseChangeUnit (Adeles E) δ), divisionNormOneFibreClass D δ x hx = q := by
      by_contra h
      exact hq (divisionNormOneFibreClassWeight_eq_zero D δ _ _ q h)
    obtain ⟨x, hx, rfl⟩ := hex
    obtain ⟨νx, hνx⟩ := compatibleMeasureExists _ (hclQ (eQ x.val)) (haar : Measure AQ)
      (divisionRationalFibreCentralizerMeasure D δ hG x hx μF)
    rw [Function.mem_support, divisionNormOneFibreClassWeight_eq_rational D δ hG μF νF hνF φ x hx
      (hcl x hx) νx hνx] at hq
    obtain ⟨y, hy⟩ := exists_ne_zero_of_twistedOrbitalIntegral_ne_zero θQ _ νx _
      (right_ne_zero_of_mul hq)
    rw [hφ] at hy
    obtain ⟨t, H, hH⟩ := exists_twistedConj_eq_of_atPlace_mem D T hT hint hy₀ hx₀K rD Y hY
      (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x.val hx) y
      (Set.mem_of_indicator_ne_zero hy)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine ⟨t, (divisionNormOneFibreClass_eq_iff D δ hdiv hG _ _ (hxt t) hx).mpr ?_⟩
    have h1 : twistedConj θ ((eQ).symm (ct t * H)) (xt t).val = x.val := by
      apply (eQ).injective
      rw [divisionRationalAdelicEquiv_twistedConj, ContinuousMulEquiv.apply_symm_apply,
        ← twistedConj_mul, hctY, hH]
    obtain ⟨m, -, hm⟩ := exists_normOne_twistedConj_eq D hdiv hG _ _ _ h1
    exact ⟨m, hm⟩
  rw [divisionFibreTotalWeight, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun t _ t' _ h => hinj t t' h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hW t, hTO t]

end Division

section Unitary

variable (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
local notation "jA" => AdelicGroupPoints.map ℚ G₀ GQ (unitaryDivisionInclusion D)
local notation "U𝔸" => (D.involution.baseChange (Adeles E)).unitary
local notation "ι₀" => unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀
local notation "σ" => D.toSecondKindInvolution
local notation "eQ" => divisionRationalAdelicEquiv D

/-- The local stable set is stable under conjugation by `G₀(ℚ_v)`. -/
theorem twistedConj_mem_placeUnitaryStableSet {a : Aˣ} {v : Place ℚ}
    {y : PlaceGroupPoints ℚ G₀ v} (hy : y ∈ placeUnitaryStableSet D a v)
    (g : PlaceGroupPoints ℚ G₀ v) :
    twistedConj (MonoidHom.id _) g y ∈ placeUnitaryStableSet D a v := by
  obtain ⟨c, hc⟩ := hy
  refine ⟨c * (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) g, ?_⟩
  rw [twistedConj_apply, MonoidHom.id_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv, hc]
  group

/-- The component at `v` of a conjugate is the conjugate of the components. -/
theorem atPlace_twistedConj_id (v : Place ℚ) (g z : H₀) :
    atPlace ℚ G₀ v (twistedConj (MonoidHom.id H₀) g z) =
      twistedConj (MonoidHom.id _) (atPlace ℚ G₀ v g) (atPlace ℚ G₀ v z) := by
  rw [twistedConj_apply, twistedConj_apply, MonoidHom.id_apply, MonoidHom.id_apply,
    _root_.map_mul, _root_.map_mul, _root_.map_inv]

/-- A point of `G₀(𝔸_ℚ)` whose image is `g⁻¹ (1 ⊗ a) g` has its components in the local stable
sets. -/
theorem atPlace_mem_placeUnitaryStableSet {a : Aˣ} {y' : H₀} {g : AQ}
    (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g) (v : Place ℚ) :
    atPlace ℚ G₀ v y' ∈ placeUnitaryStableSet D a v :=
  ⟨atPlace ℚ GQ v g, affinePointsTarget_atPlace_eq_conj D hy' v⟩

/-- **Integral conjugators at a place with the integral fibre conditions.** Let `q` be a finite
place where the integral fibre conditions hold for `a`, `y₀` a point of the local stable set in
the good level, `z` any point of the stable set and `g` a point with `g⁻¹ z g` in the good level.
Then `g⁻¹ z g = u⁻¹ y₀ u` for some `u` in the good level. -/
theorem exists_mem_unitaryGoodLevels_twistedConj_eq {a : Aˣ} {q : Global.FinitePlace ℚ}
    (hq : IsPlaceIntegralFibre D a q) {y₀ z g : PlaceGroupPoints ℚ G₀ (.inr q)}
    (hy₀ : y₀ ∈ placeUnitaryStableSet D a (.inr q)) (hy₀K : y₀ ∈ unitaryGoodLevels D (.inr q))
    (hz : z ∈ placeUnitaryStableSet D a (.inr q))
    (hg : twistedConj (MonoidHom.id _) g z ∈ unitaryGoodLevels D (.inr q)) :
    ∃ u ∈ unitaryGoodLevels D (.inr q),
      twistedConj (MonoidHom.id _) u y₀ = twistedConj (MonoidHom.id _) g z := by
  obtain ⟨-, -, hPC⟩ := hq
  obtain ⟨k, hk, hk'⟩ := hPC y₀ hy₀ _ (twistedConj_mem_placeUnitaryStableSet D hz g) hy₀K hg
  exact ⟨k, hk, hk'⟩

/-- **Gluing local conjugators.** Let `T` contain the infinite place and the finite places where
the integral fibre conditions fail for `a`, `y'` a point of `G₀(𝔸_ℚ)` with components in the
local stable sets and in the good levels outside `T`, and `Y' t` the points with components the
local representatives `rU v (t v)` at `v ∈ T` and `y'` outside `T`. If `z` has components in the
local stable sets and some conjugate `h⁻¹ z h` lies in the good levels outside `T`, then `z` is
conjugate to some `Y' t`. -/
theorem exists_twistedConj_id_eq_of_atPlace_mem {a : Aˣ} (T : Finset (Place ℚ))
    (hT : ∀ w, (.inl w : Place ℚ) ∈ T)
    (hint : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ T → IsPlaceIntegralFibre D a q)
    {y' : H₀} (hy' : ∀ v, atPlace ℚ G₀ v y' ∈ placeUnitaryStableSet D a v)
    (hy'K : ∀ i ∉ T, atPlace ℚ G₀ i y' ∈ unitaryGoodLevels D i)
    (rU : ∀ v : T, ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D a v))
    (Y' : (∀ v : T, Fin (rU v).count) → H₀)
    (hY' : IsPlaceRepresentativeFamily T
      (fun v j => ((rU v).rep j : PlaceGroupPoints ℚ G₀ v)) y' Y')
    {z : H₀} (hz : ∀ v, atPlace ℚ G₀ v z ∈ placeUnitaryStableSet D a v) (g : H₀)
    (hg : ∀ i ∉ T, atPlace ℚ G₀ i (twistedConj (MonoidHom.id H₀) g z) ∈ unitaryGoodLevels D i) :
    ∃ t, ∃ H : H₀, twistedConj (MonoidHom.id H₀) H (Y' t) = z := by
  classical
  have hcov : ∀ v : T, ∃ j : Fin (rU v).count, ∃ h : PlaceGroupPoints ℚ G₀ v,
      twistedConj (MonoidHom.id _) h ((rU v).rep j : PlaceGroupPoints ℚ G₀ v) =
        atPlace ℚ G₀ v z := fun v => by
    obtain ⟨j, h, -, hh⟩ := (rU v).covers ⟨atPlace ℚ G₀ v z, hz v⟩
    exact ⟨j, h, hh⟩
  choose t h ht using hcov
  have hout : ∀ i, i ∉ T → ∃ u ∈ unitaryGoodLevels D i,
      twistedConj (MonoidHom.id _) u (atPlace ℚ G₀ i y') =
        atPlace ℚ G₀ i (twistedConj (MonoidHom.id H₀) g z) := by
    intro i hi
    rcases i with w | q
    · exact absurd (hT w) hi
    have hgi := hg _ hi
    rw [atPlace_twistedConj_id] at hgi ⊢
    exact exists_mem_unitaryGoodLevels_twistedConj_eq D (hint q hi) (hy' _) (hy'K _ hi) (hz _) hgi
  choose u hu hu' using hout
  let fam : ∀ i, PlaceGroupPoints ℚ G₀ i := fun i =>
    if hi : i ∈ T then h ⟨i, hi⟩ * atPlace ℚ G₀ i g else u i hi
  let K' : ∀ i, Subgroup (PlaceGroupPoints ℚ G₀ i) := fun i =>
    if i ∈ T then ⊤ else unitaryGoodLevels D i
  have hK' : IsUniformlyIntegral ℚ G₀ K' :=
    (isUniformlyIntegral_unitaryGoodLevels D).of_eventuallyEq
      ((T.eventually_cofinite_notMem).mono fun i hi => by simp [K', hi])
  have hmem : ∀ i, fam i ∈ K' i := by
    intro i
    by_cases hi : i ∈ T
    · simp [K', hi]
    · simpa [K', fam, hi] using hu i hi
  have hfam : IsAdelicFamily ℚ G₀ fam := hK'.isAdelicFamily (fun i => ⟨fam i, hmem i⟩)
  have hU : twistedConj (MonoidHom.id H₀) (glue ℚ G₀ fam hfam) (Y' t) =
      twistedConj (MonoidHom.id H₀) g z := by
    apply ext_atPlace
    intro i
    rw [atPlace_twistedConj_id, atPlace_twistedConj_id, atPlace_glue]
    by_cases hi : i ∈ T
    · simp only [fam, hi, dite_true]
      rw [hY'.1 t ⟨i, hi⟩, ← twistedConj_mul, ht ⟨i, hi⟩]
    · simp only [fam, hi, dite_false]
      rw [hY'.2 t i hi, hu' i hi, atPlace_twistedConj_id]
  refine ⟨t, glue ℚ G₀ fam hfam * g⁻¹, ?_⟩
  rw [← twistedConj_mul, hU, twistedConj_mul, mul_inv_cancel, twistedConj_one]

/-- **Distinct indices give non-conjugate points.** If `Y' t` and `Y' t'` have components the
local representatives `rU v (t v)`, `rU v (t' v)` at every `v ∈ T` and are conjugate in
`G₀(𝔸_ℚ)`, then `t = t'`. -/
theorem eq_of_twistedConj_id_eq_conjugacyRepresentatives {a : Aˣ} (T : Finset (Place ℚ))
    (rU : ∀ v : T, ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D a v))
    (Y' : (∀ v : T, Fin (rU v).count) → H₀)
    (hY'T : ∀ t (v : T), atPlace ℚ G₀ v (Y' t) = ((rU v).rep (t v) : PlaceGroupPoints ℚ G₀ v))
    {t t' : ∀ v : T, Fin (rU v).count} (H : H₀)
    (h : twistedConj (MonoidHom.id H₀) H (Y' t) = Y' t') : t = t' := by
  funext v
  apply (rU v).distinct
  refine ⟨atPlace ℚ G₀ v H, Subgroup.mem_top _, ?_⟩
  have h' := congrArg (atPlace ℚ G₀ v) h
  rw [atPlace_twistedConj_id, hY'T, hY'T] at h'
  exact h'

/-- Two adelic centralizer correspondences built from equal conjugators carry a measure to the
same measure. -/
theorem map_adelicFibreCentralizerEquiv_congr {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) {y : AQ}
    (hy : y * θQ y = divisionRationalAdelicPoint D a) {y' : H₀} {g g' : AQ} (hg : g = g')
    (h₁ : jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g)
    (h₂ : jA y' = g'⁻¹ * divisionRationalAdelicPoint D a * g')
    (m : Measure (twistedCentralizer θQ y)) :
    Measure.map (adelicFibreCentralizerEquiv D ha hreg hy h₁) m =
      Measure.map (adelicFibreCentralizerEquiv D ha hreg hy h₂) m := by
  subst hg
  rfl

/-- The image of a right-invariant measure under an adelic centralizer correspondence is right
invariant. -/
local instance instIsMulRightInvariantMapAdelicFibreCentralizerEquiv {a : Aˣ}
    (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a) {y : AQ}
    (hy : y * θQ y = divisionRationalAdelicPoint D a) {y' : H₀} {g : AQ}
    (h : jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g)
    (m : Measure (twistedCentralizer θQ y)) [m.IsMulRightInvariant] :
    (Measure.map (adelicFibreCentralizerEquiv D ha hreg hy h) m).IsMulRightInvariant :=
  isMulRightInvariant_map _ m

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "aE" => baseChangeUnit (Adeles E) (D.involution.twistedNorm δ)

/-- The coordinates of a point `y'` of `G₀(𝔸_ℚ)` with image `g⁻¹ (1 ⊗ a) g` are `x⁻¹ (1 ⊗ a) x`
for the coordinates `x` of `g`. -/
theorem unitaryAdelicEquiv_eq_conj {y' : H₀} {g : AQ}
    (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D (D.involution.twistedNorm δ) * g) :
    ((unitaryAdelicEquiv D y' : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
      (Ψ (rcoord g))⁻¹ * aE * Ψ (rcoord g) := by
  rw [← divisionRationalAdelicUnits_rcoord_map, hy']
  simp only [_root_.map_mul, _root_.map_inv]
  rw [divisionRationalAdelicUnits_rcoord_adelicPoint]

/-- A quotient measure on `N₀` compatible with Haar measure and the adelic centralizer measure
built from a regular Haar measure `μF` exists. -/
theorem exists_isCompatible_unitaryAdelicCentralizerMeasure
    [(haar : Measure N₀).IsMulRightInvariant] (hG : IsConnectedReductive Gd) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (xu : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = xu⁻¹ * aE * xu) :
    ∃ νU : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x')),
      IsCompatible (twistedCentralizer (MonoidHom.id N₀) x') (haar : Measure N₀)
        (unitaryAdelicCentralizerMeasure D hG₀ δ xu hp hx'
          (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)) νU := by
  have : (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF).Regular :=
    Measure.Regular.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp).toHomeomorph
  have : (unitaryAdelicCentralizerMeasure D hG₀ δ xu hp hx'
      (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)).IsHaarMeasure :=
    (unitaryCentralizerAdelicConj D hG₀ δ xu hp hx').isHaarMeasure_map _
  have : (unitaryAdelicCentralizerMeasure D hG₀ δ xu hp hx'
      (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)).Regular :=
    Measure.Regular.map (unitaryCentralizerAdelicConj D hG₀ δ xu hp hx').toHomeomorph
  exact compatibleMeasureExists _
    (isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const)
    (haar : Measure N₀) _

/-- **The weight of the Gram class of a conjugate of `1 ⊗ a`.** Let `μF` be a regular
right-invariant Haar measure on the common fibre centralizer `C_δ`, `x₀` a norm-one point of the
twisted norm fibre of `δ`, and `z ∈ G₀(𝔸_ℚ)` with image `g⁻¹ (1 ⊗ a) g` in `G_ℚ(𝔸_ℚ)`, where `a`
is the twisted norm of `δ`. For a quotient measure `ν` compatible with Haar measure on
`G₀(𝔸_ℚ)` and the image of the division centralizer measure of `x₀` under the adelic centralizer
correspondence at `z`, the weight of the Gram class of the coordinates `x` of `g` for the
canonical norm-one average of `f` is the orbital integral of `f` at `z`. -/
theorem unitaryGramClassWeight_eq_of_conj [(haar : Measure N₀).IsMulRightInvariant]
    (hG : IsConnectedReductive Gd) (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (f : H₀ → ℂ) (x₀ : Nd)
    (hx₀ : (s).twistedNorm (coord x₀.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    {z : H₀} {g : AQ}
    (hz : jA z = g⁻¹ * divisionRationalAdelicPoint D (D.involution.twistedNorm δ) * g)
    (x : (Adeles E ⊗[E] A)ˣ) (hgx : Ψ (rcoord g) = x) (hx : x⁻¹ * aE * x ∈ U𝔸)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H₀) z)))
    (hν : IsCompatible _ (haar : Measure H₀) (Measure.map (adelicFibreCentralizerEquiv D ha
      hreg.out (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x₀.val hx₀) hz)
      (divisionRationalFibreCentralizerMeasure D δ hG x₀ hx₀ μF)) ν) :
    unitaryGramClassWeight D hG₀ δ hp (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
        (canonicalNormOneAverage ℚ G₀ hG₀ f) (unitaryGramClass σ δ ha x hx) =
      twistedOrbitalIntegral (MonoidHom.id H₀) z ν f := by
  obtain ⟨x', rfl⟩ := (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀).surjective z
  have hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x := by
    rw [unitaryNormOneEquiv_apply, ← hgx]
    exact unitaryAdelicEquiv_eq_conj D δ hz
  have hconj : g = divisionUnitaryConjugator D x := by
    apply (rcoord).injective
    apply EquivLike.injective Ψ
    rw [divisionRationalAdelicUnits_rcoord_conjugator, hgx]
  have hM : Measure.map (adelicFibreCentralizerEquiv D ha hreg.out
      (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x₀.val hx₀) hz)
      (divisionRationalFibreCentralizerMeasure D δ hG x₀ hx₀ μF) =
        unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp x hx' μF := by
    rw [← map_adelicFibreCentralizerEquiv_divisionRationalFibreCentralizerMeasure D hG₀ δ hG hp
      x₀ hx₀ x hx' μF]
    exact map_adelicFibreCentralizerEquiv_congr D ha hreg.out _ hconj hz _ _
  obtain ⟨νU, hνU⟩ := exists_isCompatible_unitaryAdelicCentralizerMeasure D hG₀ δ hG hp μF x hx'
  exact unitaryGramClassWeight_eq_rational D hG₀ δ hG hp μF f x hx' νU hνU ν
    (isCompatible_congr_measure hM hν)

open Classical in
set_option maxHeartbeats 1000000 in
/-- **The total contributing Gram-class weight as a finite sum of orbital integrals.** Let `μF`
be a regular right-invariant Haar measure on the common fibre centralizer `C_δ`, `x₀` a norm-one
point of the twisted norm fibre of `δ`, and `a` the twisted norm of `δ`. Let `T` be a finite set
of places of `ℚ` containing the infinite place such that outside `T` the integral fibre
conditions hold for `a`, `y' ∈ G₀(𝔸_ℚ)` a point with image `g⁻¹ (1 ⊗ a) g` whose components lie
in the good levels outside `T`, and `f` a restricted tensor product over `T` of local functions
`fT` and the indicators of the good levels. Let `rU v` represent the conjugacy classes of the
local stable set of `1 ⊗ a` at `v ∈ T`, `Y' t` points with components `rU v (t v)` at `v ∈ T`
and those of `y'` outside `T` and with images `(gY t)⁻¹ (1 ⊗ a) (gY t)`, and `ν' t` quotient
measures compatible with Haar measure on `G₀(𝔸_ℚ)` and the image of the division centralizer
measure of `x₀` under the adelic centralizer correspondence at `Y' t`. Then the total
contributing Gram-class weight of the canonical norm-one average of `f` is
`Σ_t O_{Y' t}(f)`. -/
theorem unitaryContributingTotalWeight_eq_sum_orbitalIntegral
    [(haar : Measure N₀).IsMulRightInvariant]
    (hG : IsConnectedReductive Gd) (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (f : H₀ → ℂ) (x₀ : Nd)
    (hx₀ : (s).twistedNorm (coord x₀.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (T : Finset (Place ℚ)) (hT : ∀ w, (.inl w : Place ℚ) ∈ T)
    (hint : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ T →
      IsPlaceIntegralFibre D (D.involution.twistedNorm δ) q)
    {y' : H₀} {g : AQ}
    (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D (D.involution.twistedNorm δ) * g)
    (hy'K : ∀ i ∉ T, atPlace ℚ G₀ i y' ∈ unitaryGoodLevels D i)
    (fT : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (hf : IsAdelicFactorization ℚ T fT (unitaryGoodLevels D) f)
    (rU : ∀ v : T, ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D (D.involution.twistedNorm δ) v))
    (Y' : (∀ v : T, Fin (rU v).count) → H₀) (gY : (∀ v : T, Fin (rU v).count) → AQ)
    (hY' : IsPlaceRepresentativeFamily T
      (fun v j => ((rU v).rep j : PlaceGroupPoints ℚ G₀ v)) y' Y')
    (hY'conj : ∀ t, jA (Y' t) =
      (gY t)⁻¹ * divisionRationalAdelicPoint D (D.involution.twistedNorm δ) * gY t)
    (ν' : ∀ t, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H₀) (Y' t))))
    (hν' : ∀ t, IsCompatible _ (haar : Measure H₀) (Measure.map (adelicFibreCentralizerEquiv D ha
      hreg.out (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x₀.val hx₀) (hY'conj t))
      (divisionRationalFibreCentralizerMeasure D δ hG x₀ hx₀ μF)) (ν' t)) :
    unitaryContributingTotalWeight D hG₀ δ hp
        (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
        (canonicalNormOneAverage ℚ G₀ hG₀ f) =
      ∑ t, twistedOrbitalIntegral (MonoidHom.id H₀) (Y' t) (ν' t) f := by
  have hdA := isDivision_of_divisionRing D
  have hxu : ∀ t, (Ψ (rcoord (gY t)))⁻¹ * aE * Ψ (rcoord (gY t)) ∈ U𝔸 := fun t => by
    rw [← unitaryAdelicEquiv_eq_conj D δ (hY'conj t)]
    exact (unitaryAdelicEquiv D (Y' t)).2
  -- the weight of the Gram class of `gY t`
  have hW : ∀ t, unitaryGramClassWeight D hG₀ δ hp
      (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF) (canonicalNormOneAverage ℚ G₀ hG₀ f)
        (unitaryGramClass σ δ ha (Ψ (rcoord (gY t))) (hxu t)) =
          twistedOrbitalIntegral (MonoidHom.id H₀) (Y' t) (ν' t) f := fun t =>
    unitaryGramClassWeight_eq_of_conj D hG₀ δ hG ha hp μF f x₀ hx₀ (hY'conj t) _ rfl (hxu t)
      (ν' t) (hν' t)
  -- distinct indices give distinct Gram classes
  have hinj : ∀ t t', unitaryGramClass σ δ ha (Ψ (rcoord (gY t))) (hxu t) =
      unitaryGramClass σ δ ha (Ψ (rcoord (gY t'))) (hxu t') → t = t' := by
    intro t t' h
    obtain ⟨c, hc, hct⟩ := (unitaryGramClass_eq_iff σ δ ha _ _ (hxu t) (hxu t')).mp h
    apply eq_of_twistedConj_id_eq_conjugacyRepresentatives D T rU Y' hY'.1
      ((unitaryAdelicEquiv D).symm ⟨c, hc⟩)
    apply (unitaryAdelicEquiv D).injective
    apply Subtype.ext
    rw [twistedConj_apply, MonoidHom.id_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv,
      MulEquiv.apply_symm_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      unitaryAdelicEquiv_eq_conj D δ (hY'conj t), unitaryAdelicEquiv_eq_conj D δ (hY'conj t')]
    exact hct
  -- every Gram class of nonzero weight is contributing and the class of some `gY t`
  have hsupp : ∀ q, unitaryGramClassWeight D hG₀ δ hp
      (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
        (canonicalNormOneAverage ℚ G₀ hG₀ f) q ≠ 0 →
      q ∈ contributingGramClasses D hG₀ δ (twistedNorm_mem_unitary_of_rational D δ hp)
        (canonicalNormOneAverage ℚ G₀ hG₀ f) ∧
      ∃ t, unitaryGramClass σ δ ha (Ψ (rcoord (gY t))) (hxu t) = q := by
    intro q hq
    have hex : ∃ (x' : N₀) (x : (Adeles E ⊗[E] A)ˣ)
        (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x),
        unitaryGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp) x
          (conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ x hx') = q := by
      by_contra h
      exact hq (dite_eq_right_of_eq_false (eq_false h))
    obtain ⟨x', x, hx', rfl⟩ := hex
    obtain ⟨νU, hνU⟩ :=
      exists_isCompatible_unitaryAdelicCentralizerMeasure D hG₀ δ hG hp μF x hx'
    rw [unitaryGramClassWeight_class D hG₀ δ hp _ _ x hx' νU hνU,
      unitaryAdelicOrbitalIntegral_eq D hG₀ δ hp _ _ x hx' νU hνU] at hq
    obtain ⟨n, hn⟩ := exists_ne_zero_of_twistedOrbitalIntegral_ne_zero (MonoidHom.id N₀) x' νU _ hq
    have hu : ((ι₀ n : U𝔸) : (Adeles E ⊗[E] A)ˣ)⁻¹ * (x⁻¹ * aE * x) *
        ((ι₀ n : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
          ((ι₀ (twistedConj (MonoidHom.id N₀) n x') : U𝔸) : (Adeles E ⊗[E] A)ˣ) := by
      rw [← hx', twistedConj_apply, MonoidHom.id_apply, _root_.map_mul, _root_.map_mul,
        _root_.map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    have hmem : ((ι₀ n : U𝔸) : (Adeles E ⊗[E] A)ˣ)⁻¹ * (x⁻¹ * aE * x) *
        ((ι₀ n : U𝔸) : (Adeles E ⊗[E] A)ˣ) ∈ U𝔸 := by
      rw [hu]
      exact (ι₀ _).2
    have hsymm : (ι₀).symm ⟨_, hmem⟩ = twistedConj (MonoidHom.id N₀) n x' :=
      (ι₀).symm_apply_eq.mpr (Subtype.ext hu)
    refine ⟨⟨x, conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ x hx', rfl, ι₀ n, hmem, ?_⟩, ?_⟩
    · rw [hsymm]
      exact hn
    · have hn' : f ((twistedConj (MonoidHom.id N₀) n x' : N₀) : H₀) ≠ 0 := by
        rw [canonicalNormOneAverage_unitary D hdA hG₀ f] at hn
        exact right_ne_zero_of_mul hn
      rw [hf] at hn'
      have hK := Set.mem_of_indicator_ne_zero hn'
      obtain ⟨t, H, hH⟩ := exists_twistedConj_id_eq_of_atPlace_mem D T hT hint
        (atPlace_mem_placeUnitaryStableSet D hy') hy'K rU Y' hY'
        (atPlace_mem_placeUnitaryStableSet D (map_unitaryNormOneHomeo_eq_conj D hG₀ δ x x' hx'))
        (n : H₀) hK
      have hH' : twistedConj (MonoidHom.id H₀) H (Y' t) = (x' : H₀) := hH
      refine ⟨t, (unitaryGramClass_eq_iff σ δ ha _ _ (hxu t) _).mpr
        ⟨unitaryAdelicEquiv D H, (unitaryAdelicEquiv D H).2, ?_⟩⟩
      rw [← unitaryAdelicEquiv_eq_conj D δ (hY'conj t), ← hx', unitaryNormOneEquiv_apply, ← hH']
      simp only [twistedConj_apply, MonoidHom.id_apply, _root_.map_mul, _root_.map_inv,
        Subgroup.coe_mul, Subgroup.coe_inv]
  have hS : (Function.support fun q => unitaryGramClassWeight D hG₀ δ hp
      (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
        (canonicalNormOneAverage ℚ G₀ hG₀ f) q) ⊆
      contributingGramClasses D hG₀ δ (twistedNorm_mem_unitary_of_rational D δ hp)
        (canonicalNormOneAverage ℚ G₀ hG₀ f) := fun q hq => (hsupp q hq).1
  have himg : (Function.support fun q => unitaryGramClassWeight D hG₀ δ hp
      (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
        (canonicalNormOneAverage ℚ G₀ hG₀ f) q) ⊆
      ↑(Finset.univ.image fun t => unitaryGramClass σ δ ha (Ψ (rcoord (gY t))) (hxu t)) := by
    intro q hq
    obtain ⟨t, ht⟩ := (hsupp q hq).2
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact ⟨t, ht⟩
  rw [unitaryContributingTotalWeight, ← finsum_mem_inter_support, Set.inter_eq_right.mpr hS,
    finsum_mem_support, finsum_eq_sum_of_support_subset _ himg,
    Finset.sum_image fun t _ t' _ h => hinj t t' h]
  exact Finset.sum_congr rfl fun t _ => hW t

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Stable comparison of the total fibre weights.** Let `δ ∈ Aˣ` have regular unitary twisted
norm `a` equal to the coordinates of a principal point `p` of `G₀`, `μF` a regular
right-invariant Haar measure on the common fibre centralizer `C_δ`, `νF` a quotient measure
compatible with Haar measure on `N_d` and `μF`, and suppose every norm-one point of the twisted
norm fibre of `δ` has a closed twisted orbit. Let `x₀` be a norm-one point of the fibre,
`y' ∈ G₀(𝔸_ℚ)` with image `g⁻¹ (1 ⊗ a) g`, `NE`, `NF` local Haar measures giving the good levels
volume one outside `S`, and `T ⊇ S` a finite set of places containing the infinite place such
that outside `T` the integral fibre conditions hold for `a` and the tail conditions of
`divisionUnitaryStableOrbital_matching` hold for `e(x₀)`, `y'` and `g`. At each `v ∈ T` let the
local functions `φT v`, `fT v` match stably (`IsPlaceStableFibreMatching`), and let `φ ∘ e⁻¹`
and `f` be the restricted tensor products over `T` of the local functions. With the families
`Y`, `Y'`, `gY` and the quotient measures `ν`, `ν'` of
`divisionFibreTotalWeight_eq_sum_twistedOrbitalIntegral` and
`unitaryContributingTotalWeight_eq_sum_orbitalIntegral`, the total class weight of the
canonical norm-one average of `φ` and the total contributing Gram-class weight of the canonical
norm-one average of `f` satisfy `c_F · W_div = 2^r · c · c_E · W_unit`, with `c_E`, `c_F` the
scalars of `NE`, `NF`, `r` the positive centre rank and `c` the Haar scalar of the restriction
of scalars. -/
theorem divisionFibreTotalWeight_eq_unitaryContributingTotalWeight
    [(haar : Measure AQ).IsMulRightInvariant] [(haar : Measure H₀).IsMulRightInvariant]
    [(haar : Measure N₀).IsMulRightInvariant]
    (hG : IsConnectedReductive Gd) (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : IsCompatible (divisionNormOneFibreCentralizer D δ) (haar : Measure Nd) μF νF)
    (φ : C_c(AG, ℂ))
    (hcl : ∀ x : Nd,
      (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) →
        IsClosed (TwistedOrbit θc x.val))
    (x₀ : Nd)
    (hx₀ : (s).twistedNorm (coord x₀.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    {S : Finset (Place ℚ)} (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S)
    {y' : H₀} {g : AQ}
    (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D (D.involution.twistedNorm δ) * g)
    (T : Finset (Place ℚ)) (hST : S ⊆ T) (hT : ∀ w, (.inl w : Place ℚ) ∈ T)
    (hint : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ T →
      IsPlaceIntegralFibre D (D.involution.twistedNorm δ) q)
    (htail : ∀ i ∉ T,
      atPlace ℚ GQ i (eQ x₀.val) ∈ divisionGoodLevels D i ∧
      IsTwistedCosetCondition (divisionRationalLocalTwist D i) (atPlace ℚ GQ i (eQ x₀.val))
        (divisionGoodLevels D i : Set (PlaceGroupPoints ℚ GQ i)) ∧
      atPlace ℚ G₀ i y' ∈ unitaryGoodLevels D i ∧
      IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ i)) (atPlace ℚ G₀ i y')
        (unitaryGoodLevels D i : Set (PlaceGroupPoints ℚ G₀ i)) ∧
      atPlace ℚ GQ i g ∈ divisionGoodLevels D i)
    (φT : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fT : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (rD : ∀ v : T, ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D (D.involution.twistedNorm δ) v))
    (rU : ∀ v : T, ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D (D.involution.twistedNorm δ) v))
    (gU : ∀ v : T, Fin (rU v).count → PlaceGroupPoints ℚ GQ v)
    (hgU : ∀ (v : T) (l : Fin (rU v).count),
      (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
        ((rU v).rep l : PlaceGroupPoints ℚ G₀ v) =
          (gU v l)⁻¹ * divisionRationalLocalPoint D v (D.involution.twistedNorm δ) * gU v l)
    (hloc : ∀ v : T, IsPlaceStableFibreMatching D ha hreg.out v
      (atPlace_mul_divisionRationalLocalTwist D
        (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x₀.val hx₀) v)
      (rD v) (rU v) (gU v) (hgU v) (NE.localMeasure v) (NF.localMeasure v) (φT v) (fT v))
    (hφ : IsAdelicFactorization ℚ T φT (divisionGoodLevels D) (φ ∘ (eQ).symm))
    (f : H₀ → ℂ) (hf : IsAdelicFactorization ℚ T fT (unitaryGoodLevels D) f)
    (Y : (∀ v : T, Fin (rD v).count) → AQ)
    (hY : IsPlaceRepresentativeFamily T
      (fun v j => ((rD v).rep j : PlaceGroupPoints ℚ GQ v)) (eQ x₀.val) Y)
    (hYfib : ∀ t, Y t * θQ (Y t) = divisionRationalAdelicPoint D (D.involution.twistedNorm δ))
    (Y' : (∀ v : T, Fin (rU v).count) → H₀) (gY : (∀ v : T, Fin (rU v).count) → AQ)
    (hY' : IsPlaceRepresentativeFamily T
      (fun v j => ((rU v).rep j : PlaceGroupPoints ℚ G₀ v)) y' Y')
    (hgY : IsPlaceRepresentativeFamily T gU g gY)
    (hY'conj : ∀ t, jA (Y' t) =
      (gY t)⁻¹ * divisionRationalAdelicPoint D (D.involution.twistedNorm δ) * gY t)
    (ν : ∀ t, Measure (LeftQuotient (twistedCentralizer θQ (Y t))))
    (hν : ∀ t, IsCompatible _ (haar : Measure AQ) (transportOrbitSubgroupMeasure
      (twistedCentralizer_divisionRationalAdelicTwist_eq D ha hreg.out (hYfib t)
        (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x₀.val hx₀))
      (divisionRationalFibreCentralizerMeasure D δ hG x₀ hx₀ μF)) (ν t))
    (ν' : ∀ t, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H₀) (Y' t))))
    (hν' : ∀ t, IsCompatible _ (haar : Measure H₀) (Measure.map (adelicFibreCentralizerEquiv D ha
      hreg.out (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x₀.val hx₀) (hY'conj t))
      (divisionRationalFibreCentralizerMeasure D δ hG x₀ hx₀ μF)) (ν' t)) :
    (NF.scalar : ℂ) * divisionFibreTotalWeight D δ νF (canonicalNormOneTest F Gd hG φ) =
      (2 : ℂ) ^ divisionPositiveCentreRank F A * (divisionRationalHaarScalar D : ℂ) *
        ((NE.scalar : ℂ) * unitaryContributingTotalWeight D hG₀ δ hp
          (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
          (canonicalNormOneAverage ℚ G₀ hG₀ f)) := by
  have hm := divisionUnitaryStableOrbital_matching D NE NF ha hreg.out
    (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x₀.val hx₀) T hST htail φT fT rD rU gU
    hgU hloc _ hφ f hf Y hY.1 hY.2 hYfib Y' gY hY'.1 hgY.1 hY'.2 hgY.2 hY'conj
    (divisionRationalFibreCentralizerMeasure D δ hG x₀ hx₀ μF) ν hν ν' hν'
  rw [divisionFibreTotalWeight_eq_sum_twistedOrbitalIntegral D δ hG ha μF νF hνF φ hcl x₀ hx₀ T
      hT hint (fun i hi => (htail i hi).1) φT hφ rD Y hY hYfib ν hν,
    unitaryContributingTotalWeight_eq_sum_orbitalIntegral D hG₀ δ hG ha hp μF f x₀ hx₀ T hT hint
      hy' (fun i hi => (htail i hi).2.2.1) fT hf rU Y' gY hY' hY'conj ν' hν', ← hm]
  ring

end Unitary

end Langlands.Shimura.HarrisClozel
