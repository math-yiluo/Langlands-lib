import Langlands.Endoscopy.CoTempered.FlagRationalEntry

/-! # Simultaneous continuation for all presented source and target flags -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  rationalInducedT2 rationalInducedNonarchimedean

universe v
open FlagLiftProducts
attribute [local instance] domainMeasurable domainBorel pairMeasurable
local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {b : ℕ+} {k : ℕ}

namespace FlagCompact

variable [IsAffine M.X.left] (δ : Index b k → rationalCharacters M)

/-- The valuation vector is computed on a preimage under the fixed algebraic
Levi embedding, independently of the choice of source parabolic. -/
def IsOrderMap (j : M ⟶ G) (δ : Index b k → rationalCharacters M)
    (H : pts(j) →* _root_.Multiplicative (Index b k → ℤ)) : Prop :=
  ∀ x : pts(j), ∃ y : rationalPoints M, rationalPoints.map j y = (x : rationalPoints G) ∧
    ∀ i, (H x).toAdd i = (rationalCharacterValuation M y).toAdd (δ i)

variable (r : ParabolicRootPresentation p l a)

omit [Smooth G.X.hom] in
theorem isOrderMap : IsOrderMap (l ≫ p) δ (Valuations.orders r δ) := by
  intro x
  refine ⟨(parabolicLeviPointHomeomorph r).symm x,?_,fun _ => rfl⟩
  rw [← parabolicLeviPointHomeomorph_apply_coe r, ContinuousMulEquiv.apply_symm_apply]

omit [Smooth G.X.hom] in
theorem IsOrderMap.eq {H : pts(l ≫ p) →* _root_.Multiplicative (Index b k → ℤ)}
    (h : IsOrderMap (l ≫ p) δ H) : H = Valuations.orders r δ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y,hy,hv⟩ := h x
  have e : (parabolicLeviPointHomeomorph r).symm x = y := by
    apply (parabolicLeviPointHomeomorph r).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact Subtype.ext hy.symm
  apply _root_.Multiplicative.toAdd.injective
  funext i
  change (H x).toAdd i = (rationalCharacterValuation M
    ((parabolicLeviPointHomeomorph r).symm x)).toAdd (δ i)
  rw [e,hv]

variable (C : FlagCompact G) (hG : IsConnectedReductive G)
  (axis : Index b k → cocharacterLattice A) (m : Index b k → ℤ)
  (nz : ∀ i, m i ≠ 0)
  (powers : ∀ d i, latticePairing A (rationalCharacters.equivCharacterLattice A
    (characterRestrict a (δ d))) (axis i) = if i = d then m i else 0)
  (full : ∀ y : cocharacterLattice A, ∃ n : ℤ, n ≠ 0 ∧
    n • y ∈ Submodule.span ℤ (Set.range axis))
  (π : SmoothRep.{0,u,v} ℂ pts(j)) (admissible : π.IsAdmissible) (length : π.HasFiniteLength)
  {H : pts(j) →* _root_.Multiplicative (Index b k → ℤ)} (ord : IsOrderMap j δ H)
  (mass : LeviParabolic pts(j) → LeviParabolic pts(j) → ℝ≥0)

local notation "τ" => unramifiedTwist π.representation H (LocalField.residueCardinality F)

include hG nz powers full admissible length ord in
/-- One common inducing family and one orbit mass function suffice for
all pairs of presented rational parabolics. -/
theorem pairEntry {U W : LeviParabolic pts(j)} (hu : Presented a j U) (hw : Presented a j W)
    (hm : mass U W ≠ 0) :
    ∃ T, MeromorphicPair C.K.toSubgroup U W (τ) T ∧
      ∃ V : Set (Parameters b k), IsOpen V ∧ V.Nonempty ∧
        ∀ p ∈ V, U.Realizes W ((τ) p) (volumes C.compact mass U W) (T p) := by
  obtain ⟨P,p,l,r,hj,hP,hN⟩ := hu
  subst j
  have h := ord.eq δ r
  subst H
  have hU : U = (series r C δ π).D.toLevi := LeviParabolic.ext_of_eq hP hN
  subst U
  obtain ⟨T,mer,V,ho,hv,real⟩ :=
    entry C r hG δ axis m nz powers full π admissible length hw _ hm
  exact ⟨T,mer,V,ho,hv,real⟩

include hG nz powers full admissible length ord in
/-- Supply every unlisted non-diagonal pair of an arbitrary collection
of initial entries. -/
theorem remaining {Idx : Type*} (I : Idx → InitialPair C.K.toSubgroup (τ))
    {S : Set (LeviParabolic pts(j))} (pres : ∀ U ∈ S, Presented a j U)
    (hm : ∀ U ∈ S, ∀ W ∈ S, U ≠ W → mass U W ≠ 0) :
    InitialPair.RemainingAway I S (volumes C.compact mass) := by
  intro U hU W hW hne _
  exact pairEntry δ C hG axis m nz powers full π admissible length ord mass (pres U hU) (pres W hW)
    (hm U hU W hW hne)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagCompact
