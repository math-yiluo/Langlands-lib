import Langlands.Shimura.Unitary.HarrisClozelStableFibreClasses
import Langlands.Shimura.Unitary.HarrisClozelFibreClosedOrbits
import Langlands.Shimura.Unitary.HarrisClozelPlaceRepresentatives
import Langlands.Shimura.Unitary.HarrisClozelGoodPlaceStableMatching
import Langlands.Shimura.Unitary.HarrisClozelUnitaryFibreCoset
import Langlands.TraceFormula.AdelicFactorizationEnlargement

/-! # The weighted fibre identity from local matching at finitely many places

For the Harris division datum `D` and a unit `δ` of `A` whose twisted norm `a` is regular and
equal to the coordinates of a principal point `p` of the unitary group, the Library's comparison
`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight` of the total fibre weights needs a
norm-one fibre point `x₀`, a point `y'` of `G₀(𝔸_ℚ)` conjugate to `1 ⊗ a`, a finite set `T` of
places outside which the integral fibre and tail conditions hold, local stable matchings at the
places of `T`, families of global points built from local representatives, and compatible
quotient measures. This module constructs all of these data: `x₀` is the principal point of `δ`,
`y'` the point `p`, `T = fibreTailPlaces D hG₀ δ ha hp S`, the local functions outside `S` the
characteristic functions of the good levels, and the representatives and measures are chosen.
The comparison then holds as soon as the local functions match stably at the places of a finite
set `S` containing the infinite place and the bad finite places
(`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_of_places`). -/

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
attribute [local instance] isMulRightInvariant_map

/-- Carrying a right-invariant measure along an equality of subgroups keeps right invariance. -/
local instance instIsMulRightInvariantTransportOrbitSubgroupMeasureOfPlaces {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m0 : Measure H)
    [m0.IsMulRightInvariant] : (transportOrbitSubgroupMeasure h m0).IsMulRightInvariant :=
  transportOrbitSubgroupMeasure_isMulRightInvariant h m0

section Generic

/-- A finite exceptional set for a property holding at all but finitely many points. -/
theorem exists_finset_of_eventually_cofinite {α : Type*} {P : α → Prop}
    (h : ∀ᶠ x in Filter.cofinite, P x) : ∃ B : Finset α, ∀ x ∉ B, P x :=
  ⟨(Filter.eventually_cofinite.mp h).toFinset, fun _ hx =>
    by_contra fun h' => hx ((Set.Finite.mem_toFinset _).mpr h')⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A compatible quotient measure exists for a measure carried along an equality of closed
subgroups. -/
theorem exists_isCompatible_transportOrbitSubgroupMeasure {H H' : Subgroup G} (h : H' = H)
    (hH : IsClosed (H : Set G)) (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    [μG.IsMulRightInvariant] (m0 : Measure H) [m0.IsHaarMeasure] [m0.Regular]
    [m0.IsMulRightInvariant] :
    ∃ ν : Measure (LeftQuotient H'), IsCompatible H' μG (transportOrbitSubgroupMeasure h m0) ν := by
  subst h
  exact compatibleMeasureExists _ hH μG m0

/-- A compatible quotient measure exists for the image of a Haar measure under an isomorphism of
topological groups onto a closed subgroup. -/
theorem exists_isCompatible_map_continuousMulEquiv {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (e : K ≃ₜ* H) (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    [μG.IsMulRightInvariant] (m0 : Measure K) [m0.IsHaarMeasure] [m0.Regular]
    [m0.IsMulRightInvariant] :
    ∃ ν : Measure (LeftQuotient H), IsCompatible H μG (Measure.map e m0) ν := by
  have : (Measure.map e m0).IsHaarMeasure := e.isHaarMeasure_map m0
  have : (Measure.map e m0).Regular := Measure.Regular.map e.toHomeomorph
  have : (Measure.map e m0).IsMulRightInvariant := isMulRightInvariant_map e m0
  exact compatibleMeasureExists H hH μG _

end Generic

section Families

variable {K : Type} [Field K] [NumberField K]
  {G : GroupScheme (AlgebraicGeometry.Spec (CommRingCat.of K))}
  [AlgebraicGeometry.IsAffine G.X.left]

/-- **Families of global points from local representatives.** For a finite set `T` of places,
local points `rep v j` at the places `v ∈ T` and an adelic point `y₀`, there are adelic points
`Y t` with components `rep v (t v)` at `v ∈ T` and the components of `y₀` outside `T`. -/
theorem exists_isPlaceRepresentativeFamily (T : Finset (Place K)) {m : T → ℕ}
    (rep : ∀ v : T, Fin (m v) → PlaceGroupPoints K G v) (y₀ : AdelicGroupPoints K G) :
    ∃ Y : (∀ v : T, Fin (m v)) → AdelicGroupPoints K G, IsPlaceRepresentativeFamily T rep y₀ Y := by
  classical
  let x : (∀ v : T, Fin (m v)) → ∀ i, PlaceGroupPoints K G i := fun t i =>
    if h : i ∈ T then rep ⟨i, h⟩ (t ⟨i, h⟩) else atPlace K G i y₀
  have hT : ∀ᶠ v : FinitePlace K in Filter.cofinite, (.inr v : Place K) ∉ T :=
    Filter.eventually_cofinite.mpr
      ((T.finite_toSet.preimage Sum.inr_injective.injOn).subset fun _ hv => not_not.mp hv)
  have hx : ∀ t, IsAdelicFamily K G (x t) := fun t =>
    isAdelicFamily_of_eventually_eq K G (x t) y₀ (hT.mono fun v hv => dite_eq_right hv)
  refine ⟨fun t => glue K G (x t) (hx t), fun t v => ?_, fun t i hi => ?_⟩
  · rw [atPlace_glue]
    exact dite_eq_left v.2
  · rw [atPlace_glue]
    exact dite_eq_right hi

end Families

section Assembly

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
local notation "θQ" => divisionRationalAdelicTwist D
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "rcoord" =>
  FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ))
local notation "Ψ" => divisionRationalAdelicUnits (E := E) (F := F) (A := A)
local notation "s" => D.involution.baseChange (Adeles E)
local notation "θc" => divisionAdelicInvolutionContinuous D
local notation "eQ" => divisionRationalAdelicEquiv D

variable (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
local notation "jA" => AdelicGroupPoints.map ℚ G₀ GQ (unitaryDivisionInclusion D)

include hG₀ in
/-- The image in `G_ℚ(𝔸_ℚ)` of a principal norm-one point `p` of `G₀` is the rational point
`1 ⊗ g` for the coordinates `g ∈ Aˣ` of `p`. -/
theorem map_rationalNormOne_eq_divisionRationalAdelicPoint (p : Γ₀) :
    jA ((p : N₀) : H₀) =
      divisionRationalAdelicPoint D ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) := by
  apply (rcoord).injective
  apply EquivLike.injective Ψ
  rw [divisionRationalAdelicUnits_rcoord_map, divisionRationalAdelicUnits_rcoord_adelicPoint,
    ← unitaryNormOneEquiv_apply D (isDivision_of_divisionRing D) hG₀,
    unitaryNormOneEquiv_rational]

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

include hG₀ in
/-- **The tail conditions at almost all places.** For `δ` with regular unitary twisted norm `a`
equal to the coordinates of a principal point `p` of `G₀`, at all but finitely many primes `q`
the integral fibre conditions hold for `a`, the component of the principal point `1 ⊗ δ` lies in
the good level and satisfies the twisted coset condition, and the component of `p` lies in the
good level and satisfies the coset condition. -/
theorem eventually_fibreTail (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ) :
    ∀ᶠ q : Global.FinitePlace ℚ in Filter.cofinite,
      IsPlaceIntegralFibre D (D.involution.twistedNorm δ) q ∧
      atPlace ℚ GQ (.inr q) (eQ (divisionRationalNormOne F A δ).val) ∈
        divisionGoodLevels D (.inr q) ∧
      IsTwistedCosetCondition (divisionRationalLocalTwist D (.inr q))
        (atPlace ℚ GQ (.inr q) (eQ (divisionRationalNormOne F A δ).val))
        (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q))) ∧
      atPlace ℚ G₀ (.inr q) ((p : N₀) : H₀) ∈ unitaryGoodLevels D (.inr q) ∧
      IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ (.inr q)))
        (atPlace ℚ G₀ (.inr q) ((p : N₀) : H₀))
        (unitaryGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ G₀ (.inr q))) := by
  have hsep : (Langlands.CentralSimple.reducedCharpoly F A
      ((D.rationalInvolution.twistedNorm δ : Aˣ) : A)).Separable := by
    rw [rationalInvolution_twistedNorm]
    exact hreg.out
  filter_upwards [eventually_isPlaceIntegralFibre D ha hreg.out,
    eventually_isTwistedCosetCondition_divisionGoodLevels D δ hsep,
    eventually_atPlace_mem_unitaryGoodLevels D ((p : N₀) : H₀),
    eventually_isTwistedCosetCondition_unitaryGoodLevels D (D.involution.twistedNorm δ) hreg.out]
    with q h1 h2 h3 h4
  rw [divisionRationalAdelicEquiv_divisionRationalNormOne, atPlace_divisionRationalAdelicPoint]
  refine ⟨h1, h2.1, h2.2, h3, h4 _ h3 ⟨1, ?_⟩⟩
  rw [← atPlace_map, map_rationalNormOne_eq_divisionRationalAdelicPoint D hG₀ p, hp,
    atPlace_divisionRationalAdelicPoint, inv_one, one_mul, mul_one]

include hG₀ in
open Classical in
/-- **The places of the comparison.** The finite set `T ⊇ S` consisting of `S`, the infinite
place and the primes where one of the conditions of `eventually_fibreTail` fails. -/
def fibreTailPlaces (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (S : Finset (Place ℚ)) : Finset (Place ℚ) :=
  S ∪ (Finset.univ.image Sum.inl ∪
    (exists_finset_of_eventually_cofinite (eventually_fibreTail D hG₀ δ ha hp)).choose.image
      Sum.inr)

include hG₀ in
open Classical in
theorem subset_fibreTailPlaces (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (S : Finset (Place ℚ)) : S ⊆ fibreTailPlaces D hG₀ δ ha hp S :=
  Finset.subset_union_left

include hG₀ in
open Classical in
theorem inl_mem_fibreTailPlaces (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (S : Finset (Place ℚ)) (w : NumberField.InfinitePlace ℚ) :
    (.inl w : Place ℚ) ∈ fibreTailPlaces D hG₀ δ ha hp S :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))

include hG₀ in
open Classical in
/-- Outside `fibreTailPlaces` all conditions of `eventually_fibreTail` hold. -/
theorem fibreTail_of_not_mem (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (S : Finset (Place ℚ)) {q : Global.FinitePlace ℚ}
    (hq : (.inr q : Place ℚ) ∉ fibreTailPlaces D hG₀ δ ha hp S) :
    IsPlaceIntegralFibre D (D.involution.twistedNorm δ) q ∧
      atPlace ℚ GQ (.inr q) (eQ (divisionRationalNormOne F A δ).val) ∈
        divisionGoodLevels D (.inr q) ∧
      IsTwistedCosetCondition (divisionRationalLocalTwist D (.inr q))
        (atPlace ℚ GQ (.inr q) (eQ (divisionRationalNormOne F A δ).val))
        (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q))) ∧
      atPlace ℚ G₀ (.inr q) ((p : N₀) : H₀) ∈ unitaryGoodLevels D (.inr q) ∧
      IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ (.inr q)))
        (atPlace ℚ G₀ (.inr q) ((p : N₀) : H₀))
        (unitaryGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ G₀ (.inr q))) :=
  (exists_finset_of_eventually_cofinite (eventually_fibreTail D hG₀ δ ha hp)).choose_spec q
    fun h => hq (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))

variable [FiniteDimensional E A] {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

include C in
open Classical in
set_option maxHeartbeats 1000000 in
/-- **The weighted fibre identity from local matching on `S`.** Let `δ ∈ Aˣ` have regular
unitary twisted norm `a` equal to the coordinates of a principal point `p` of `G₀`, `μF` a
regular right-invariant Haar measure on the common fibre centralizer `C_δ` and `νF` a quotient
measure compatible with Haar measure on `N_d` and `μF`. Let `S` be a finite set of places
containing the infinite place and all primes that are not good for `D`, `NE`, `NF` local Haar
measures giving the good levels volume one outside `S`, and `φ ∘ e⁻¹`, `f` restricted tensor
products over `S` of local functions `φS v`, `fS v` that match stably on the fibre of `1 ⊗ a` at
every `v ∈ S` for every choice of representatives. Then
`c_F · W_div = 2^r · c · c_E · W_unit` for the total class weight `W_div` of the canonical
norm-one average of `φ` and the total contributing Gram-class weight `W_unit` of the canonical
norm-one average of `f`, with the constants of
`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight`. -/
theorem divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_of_places
    [(haar : Measure AQ).IsMulRightInvariant] [(haar : Measure H₀).IsMulRightInvariant]
    [(haar : Measure N₀).IsMulRightInvariant]
    (hG : IsConnectedReductive Gd) (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : IsCompatible (divisionNormOneFibreCentralizer D δ) (haar : Measure Nd) μF νF)
    (φ : C_c(AG, ℂ)) {S : Finset (Place ℚ)}
    (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S)
    (hS : ∀ w, (.inl w : Place ℚ) ∈ S)
    (hSgood : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ S → IsDivisionGoodPlace D q)
    (φS : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fS : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (hlocS : ∀ v ∈ S, ∀ {y₀ : PlaceGroupPoints ℚ GQ v}
      (hy₀ : y₀ ∈ placeTwistedFibre D (D.involution.twistedNorm δ) v)
      (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D v)
        (placeTwistedFibre D (D.involution.twistedNorm δ) v))
      (rU : ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
        (placeUnitaryStableSet D (D.involution.twistedNorm δ) v))
      (gU : Fin rU.count → PlaceGroupPoints ℚ GQ v)
      (hgU : ∀ l, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
        (rU.rep l : PlaceGroupPoints ℚ G₀ v) =
          (gU l)⁻¹ * divisionRationalLocalPoint D v (D.involution.twistedNorm δ) * gU l),
      IsPlaceStableFibreMatching D ha hreg.out v hy₀ rD rU gU hgU (NE.localMeasure v)
        (NF.localMeasure v) (φS v) (fS v))
    (hφ : IsAdelicFactorization ℚ S φS (divisionGoodLevels D) (φ ∘ (eQ).symm))
    (f : H₀ → ℂ) (hf : IsAdelicFactorization ℚ S fS (unitaryGoodLevels D) f) :
    (NF.scalar : ℂ) * divisionFibreTotalWeight D δ νF (canonicalNormOneTest F Gd hG φ) =
      (2 : ℂ) ^ divisionPositiveCentreRank F A * (divisionRationalHaarScalar D : ℂ) *
        ((NE.scalar : ℂ) * unitaryContributingTotalWeight D hG₀ δ hp
          (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
          (canonicalNormOneAverage ℚ G₀ hG₀ f)) := by
  have : ∀ v, (NE.localMeasure v).IsHaarMeasure := NE.local_isHaar
  have : ∀ v, (NF.localMeasure v).IsHaarMeasure := NF.local_isHaar
  have : ∀ v, (NE.localMeasure v).IsMulRightInvariant := NE.local_rightInvariant
  have : ∀ v, (NF.localMeasure v).IsMulRightInvariant := NF.local_rightInvariant
  -- the norm-one fibre point and the unitary point
  have hx₀ : (s).twistedNorm (coord (divisionRationalNormOne F A δ).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) δ) := by
    rw [coord_divisionRationalNormOne]
  have hfib := divisionRationalAdelicEquiv_mul_twist_of_fibre D δ
    (divisionRationalNormOne F A δ).val hx₀
  have hjy : jA ((p : N₀) : H₀) = divisionRationalAdelicPoint D (D.involution.twistedNorm δ) := by
    rw [map_rationalNormOne_eq_divisionRationalAdelicPoint D hG₀ p, hp]
  have hy' : jA ((p : N₀) : H₀) =
      (1 : AQ)⁻¹ * divisionRationalAdelicPoint D (D.involution.twistedNorm δ) * 1 := by
    rw [hjy, inv_one, one_mul, mul_one]
  -- the places
  set T := fibreTailPlaces D hG₀ δ ha hp S with hTdef
  have hST : S ⊆ T := subset_fibreTailPlaces D hG₀ δ ha hp S
  have hT : ∀ w, (.inl w : Place ℚ) ∈ T := inl_mem_fibreTailPlaces D hG₀ δ ha hp S
  have hint : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ T →
      IsPlaceIntegralFibre D (D.involution.twistedNorm δ) q := fun q hq =>
    (fibreTail_of_not_mem D hG₀ δ ha hp S hq).1
  have htail : ∀ i ∉ T,
      atPlace ℚ GQ i (eQ (divisionRationalNormOne F A δ).val) ∈ divisionGoodLevels D i ∧
      IsTwistedCosetCondition (divisionRationalLocalTwist D i)
        (atPlace ℚ GQ i (eQ (divisionRationalNormOne F A δ).val))
        (divisionGoodLevels D i : Set (PlaceGroupPoints ℚ GQ i)) ∧
      atPlace ℚ G₀ i ((p : N₀) : H₀) ∈ unitaryGoodLevels D i ∧
      IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ i))
        (atPlace ℚ G₀ i ((p : N₀) : H₀))
        (unitaryGoodLevels D i : Set (PlaceGroupPoints ℚ G₀ i)) ∧
      atPlace ℚ GQ i (1 : AQ) ∈ divisionGoodLevels D i := by
    intro i hi
    rcases i with w | q
    · exact absurd (hT w) hi
    · obtain ⟨-, h1, h2, h3, h4⟩ := fibreTail_of_not_mem D hG₀ δ ha hp S hi
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [_root_.map_one]
      exact one_mem _
  -- closed orbits
  have hcl : ∀ x : Nd,
      (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) →
        IsClosed (TwistedOrbit θc x.val) := fun x hx =>
    isClosed_divisionTwistedOrbit_of_fibre D hG δ ha hreg.out
      (fun v => nonempty_placeFibreRepresentatives D C δ v) x hx
  -- local representatives
  let rD : ∀ v : T, ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D (D.involution.twistedNorm δ) v) := fun v =>
    (nonempty_placeFibreRepresentatives D C δ v).some
  let rU : ∀ v : T, ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D (D.involution.twistedNorm δ) v) := fun v =>
    (nonempty_placeStableRepresentatives D C δ ha v).some
  have hgU' : ∀ (v : T) (l : Fin (rU v).count), ∃ g : PlaceGroupPoints ℚ GQ v,
      (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
        ((rU v).rep l : PlaceGroupPoints ℚ G₀ v) =
          g⁻¹ * divisionRationalLocalPoint D v (D.involution.twistedNorm δ) * g := fun v l =>
    ((rU v).rep l).2
  choose gU hgU using hgU'
  -- local functions
  let φT : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ := fun i =>
    if i ∈ S then φS i else (divisionGoodLevels D i : Set (PlaceGroupPoints ℚ GQ i)).indicator 1
  let fT : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ := fun i =>
    if i ∈ S then fS i else (unitaryGoodLevels D i : Set (PlaceGroupPoints ℚ G₀ i)).indicator 1
  have hφT : IsAdelicFactorization ℚ T φT (divisionGoodLevels D) (φ ∘ (eQ).symm) :=
    hφ.of_subset hST (fun i hi => ite_eq_left hi) (fun i _ hi => ite_eq_right hi)
  have hfT : IsAdelicFactorization ℚ T fT (unitaryGoodLevels D) f :=
    hf.of_subset hST (fun i hi => ite_eq_left hi) (fun i _ hi => ite_eq_right hi)
  have hloc : ∀ v : T, IsPlaceStableFibreMatching D ha hreg.out v
      (atPlace_mul_divisionRationalLocalTwist D hfib v)
      (rD v) (rU v) (gU v) (hgU v) (NE.localMeasure v) (NF.localMeasure v) (φT v) (fT v) := by
    rintro ⟨v, hvT⟩
    by_cases hvS : v ∈ S
    · have h1 : φT v = φS v := ite_eq_left hvS
      have h2 : fT v = fS v := ite_eq_left hvS
      rw [h1, h2]
      exact hlocS v hvS _ _ _ _ _
    · rcases v with w | q
      · exact absurd (hS w) hvS
      · have h1 : φT (.inr q) = (divisionGoodLevels D (.inr q) :
            Set (PlaceGroupPoints ℚ GQ (.inr q))).indicator fun _ => (1 : ℂ) := ite_eq_right hvS
        have h2 : fT (.inr q) = (unitaryGoodLevels D (.inr q) :
            Set (PlaceGroupPoints ℚ G₀ (.inr q))).indicator fun _ => (1 : ℂ) := ite_eq_right hvS
        rw [h1, h2]
        exact isPlaceStableFibreMatching_indicator_goodLevels D ha hreg.out (hSgood q hvS) _ _ _ _ _
          _ _ (NE.unit_volume _ hvS) (NF.unit_volume _ hvS)
  -- families of global points
  obtain ⟨Y, hY⟩ := exists_isPlaceRepresentativeFamily T
    (fun v j => ((rD v).rep j : PlaceGroupPoints ℚ GQ v)) (eQ (divisionRationalNormOne F A δ).val)
  obtain ⟨Y', hY'⟩ := exists_isPlaceRepresentativeFamily T
    (fun v j => ((rU v).rep j : PlaceGroupPoints ℚ G₀ v)) ((p : N₀) : H₀)
  obtain ⟨gY, hgY⟩ := exists_isPlaceRepresentativeFamily T gU (1 : AQ)
  have hYfib : ∀ t,
      Y t * θQ (Y t) = divisionRationalAdelicPoint D (D.involution.twistedNorm δ) := by
    intro t
    apply ext_atPlace
    intro i
    rw [_root_.map_mul, atPlace_divisionRationalAdelicTwist, atPlace_divisionRationalAdelicPoint]
    by_cases hi : i ∈ T
    · rw [show atPlace ℚ GQ i (Y t) = _ from hY.1 t ⟨i, hi⟩]
      exact ((rD ⟨i, hi⟩).rep (t ⟨i, hi⟩)).2
    · rw [hY.2 t i hi]
      exact atPlace_mul_divisionRationalLocalTwist D hfib i
  have hY'conj : ∀ t, jA (Y' t) =
      (gY t)⁻¹ * divisionRationalAdelicPoint D (D.involution.twistedNorm δ) * gY t := by
    intro t
    apply ext_atPlace
    intro i
    rw [atPlace_map, _root_.map_mul, _root_.map_mul, _root_.map_inv,
      atPlace_divisionRationalAdelicPoint]
    by_cases hi : i ∈ T
    · rw [show atPlace ℚ G₀ i (Y' t) = _ from hY'.1 t ⟨i, hi⟩,
        show atPlace ℚ GQ i (gY t) = _ from hgY.1 t ⟨i, hi⟩]
      exact hgU ⟨i, hi⟩ (t ⟨i, hi⟩)
    · rw [hY'.2 t i hi, hgY.2 t i hi, ← atPlace_map, hjy, atPlace_divisionRationalAdelicPoint,
        _root_.map_one, inv_one, one_mul, mul_one]
  -- quotient measures
  have hclQ : IsClosed (twistedCentralizer θQ (eQ (divisionRationalNormOne F A δ).val) :
      Set AQ) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul
      (continuous_divisionRationalAdelicTwist D)) continuous_const
  choose ν hν using fun t => exists_isCompatible_transportOrbitSubgroupMeasure
    (twistedCentralizer_divisionRationalAdelicTwist_eq D ha hreg.out (hYfib t) hfib) hclQ
    (haar : Measure AQ)
    (divisionRationalFibreCentralizerMeasure D δ hG (divisionRationalNormOne F A δ) hx₀ μF)
  choose ν' hν' using fun t => exists_isCompatible_map_continuousMulEquiv
    (isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const)
    (adelicFibreCentralizerEquiv D ha hreg.out hfib (hY'conj t)) (haar : Measure H₀)
    (divisionRationalFibreCentralizerMeasure D δ hG (divisionRationalNormOne F A δ) hx₀ μF)
  exact divisionFibreTotalWeight_eq_unitaryContributingTotalWeight D hG₀ δ hG ha hp μF νF hνF φ
    hcl (divisionRationalNormOne F A δ) hx₀ NE NF hy' T hST hT hint htail φT fT rD rU gU hgU
    hloc hφT f hfT Y hY hYfib Y' gY hY' hgY hY'conj ν hν ν' hν'

end Assembly

end Langlands.Shimura.HarrisClozel
