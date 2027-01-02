import Langlands.Endoscopy.CoTempered.FlagRayEntry
import Langlands.Endoscopy.CoTempered.FlagReflectedCone
import Langlands.Endoscopy.CoTempered.FlagRemaining

/-! # Two rational intertwining integrals on reflected rays -/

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

open Filter
open scoped ComplexConjugate
variable [IsAffine M.X.left] {P' : GroupScheme (Spec (CommRingCat.of F))}
  {p' : P' ⟶ G} {l' : M ⟶ P'} (r : ParabolicRootPresentation p l a)
  (r' : ParabolicRootPresentation p' l' a) (hG : IsConnectedReductive G)
  (δ : Index b k → rationalCharacters M) (C : FlagCompact G)

local notation "Λ" => Parameters b k
local notation "ρ₀" => reflectedParameters b k
local notation "u₁" => r.leviSubgroup_isGeometricUnipotentRadical_radicalHom

section Direct
variable (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
  (admissible : π.IsAdmissible) (length : π.HasFiniteLength)
  {Q : LeviParabolic (parabolicLeviPointSubgroup p l)}
  (hj : l' ≫ p' = l ≫ p) (hP : Q.P = pts(p')) (hN : Q.N = pts(r'.radicalHom ≫ p'))
local notation "X₀" => series r C δ π

include admissible length hj hP hN in
private theorem admitsRay (x : Λ) (hx : FlagCone.Strict r r' hG δ x) :
    (X₀).AdmitsAlong Q (fun j => j • x) := by
  rcases Q with ⟨Y,Z,d,c⟩
  change Y = _ at hP
  change Z = _ at hN
  subst Y Z
  intro closed proj iw vol mu muI h₁ h₂ h₃ h₄ h₅ h₆ compat
  let X : FlagSeries.{u,v} G b k := ⟨A,M,P,p,l,a,r,δ,π⟩
  let : LocallyOfFiniteType M.X.hom := FlagSeries.finiteType X
  let : Mono r.data.i.hom.hom.left := FlagSeries.monoSplit X
  let : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := FlagSeries.monoFactor X
  let : Fintype (relativeWeylGroup r.data.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup r.data.i r.isCompatible.maximalSplit)
  change Measure ((pts(r.radicalHom ≫ p)).subgroupOf (pts(r'.radicalHom ≫ p'))) at muI
  change Measure (QuotientSpace (U := pts(r.radicalHom ≫ p)) (pts(r'.radicalHom ≫ p'))) at vol
  change Measure (pts(r'.radicalHom ≫ p')) at mu
  let : IsHaarMeasure mu := h₁
  let : mu.Regular := h₂
  let : IsMulRightInvariant mu := h₃
  let : IsHaarMeasure muI := h₄
  let : muI.Regular := h₅
  let : IsMulRightInvariant muI := h₆
  let := (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
  let h := Valuations.rational_kernel r δ
  apply BlockOrders.rationalRegionAlong r r' hG hj.symm u₁
    r'.leviSubgroup_isGeometricUnipotentRadical_radicalHom
    r'.oppositeDecompositionModel.parabolic_rep r'.leviSubgroup_isGeometricUnipotentRadical_oppositeModel
    (split r u₁) (radical_closed r u₁) d c C.K C.compact (parabolic_closed r) closed
    (iwasawa r C) iw (projection r u₁) proj vol mu muI compat π admissible length
    (X₀).ν (X₀).continuous h (fun j : ℕ => (X₀).χ (j • x))
    (Valuations.onLevi r δ x) (Valuations.onLevi r δ 0) hx
  intro j
  simpa only [add_zero] using! Valuations.onLevi_ray r δ x 0 j

end Direct

variable (π : SmoothRep.{0,u,v} ℂ pts(j)) (admissible : π.IsAdmissible) (length : π.HasFiniteLength)
  {H : pts(j) →* _root_.Multiplicative (Index b k → ℤ)} (ord : IsOrderMap j δ H)
  (mass : LeviParabolic pts(j) → LeviParabolic pts(j) → ℝ≥0)
  {U W : LeviParabolic pts(j)}
local notation "τ" => unramifiedTwist π.representation H (LocalField.residueCardinality F)
local notation "vol" => volumes C.compact mass

include admissible length ord in
private theorem rayEntry (hu : l ≫ p = j) (huP : U.P = pts(p)) (huN : U.N = pts(r.radicalHom ≫ p))
    (hw : l' ≫ p' = j) (hwP : W.P = pts(p')) (hwN : W.N = pts(r'.radicalHom ≫ p'))
    (hm : mass U W ≠ 0) (x : Λ) (hx : FlagCone.Strict r r' hG δ x) :
    Series.MixedEntryAlong C.K.toSubgroup U W (τ) (vol U W) (fun j => j • x) := by
  subst j
  have h := ord.eq δ r
  subst H
  have hU : U = (series r C δ π).D.toLevi := LeviParabolic.ext_of_eq huP huN
  subst U
  have hQ : Presented a (l ≫ p) W := ⟨_,_,_,r',hw,hwP,hwN⟩
  let X₀ := series r C δ π
  obtain ⟨closed,proj,iw⟩ := hQ.geometry C
  have ent : (X₀).EntireTwists := (Valuations.rational r δ).entireTwists (X₀).D
    (parabolic_closed r) (isClosed_parabolicLeviPointSubgroup r) (projection r u₁)
    C.compact (iwasawa r C) π
  exact X₀.entryAlong W closed proj iw ent ⟨radical_cover r u₁ rfl,hQ.cover.2⟩ _ hm _
    (admitsRay r r' hG δ C π admissible length hw hwP hwN x hx)

/-- Rational presentations of both parabolics inducing the same Weyl
form on the given split component. -/
def CommonForm (a : A.toGrp ⟶ M) (j : M ⟶ G) (hG : IsConnectedReductive G)
    (U W : LeviParabolic pts(j)) : Prop :=
  ∃ (P : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (l : M ⟶ P)
    (r : ParabolicRootPresentation p l a), l ≫ p = j ∧ U.P = pts(p) ∧
    U.N = pts(r.radicalHom ≫ p) ∧
  ∃ (P' : GroupScheme (Spec (CommRingCat.of F))) (p' : P' ⟶ G) (l' : M ⟶ P')
    (r' : ParabolicRootPresentation p' l' a), l' ≫ p' = j ∧ W.P = pts(p') ∧
    W.N = pts(r'.radicalHom ≫ p') ∧ FlagCone.form r hG = FlagCone.form r' hG

include admissible length ord in
/-- The two entries have their given masses on open neighborhoods of
every sufficiently late pair of reflected parameters. -/
theorem pairedRays (axis : Index b k → cocharacterLattice A) (m : Index b k → ℤ)
    (nz : ∀ i, m i ≠ 0)
    (powers : ∀ d i, latticePairing A (rationalCharacters.equivCharacterLattice A
      (characterRestrict a (δ d))) (axis i) = if i = d then m i else 0)
    (full : ∀ y : cocharacterLattice A, ∃ n : ℤ, n ≠ 0 ∧
      n • y ∈ Submodule.span ℤ (Set.range axis))
    (pair : CommonForm a j hG U W) (hm : mass U W ≠ 0) (hm' : mass W U ≠ 0) :
    ∃ x : Λ, Series.MixedEntryAlong C.K.toSubgroup U W (τ) (vol U W) (fun n => n • x) ∧
      Series.MixedEntryAlong C.K.toSubgroup W U (τ) (vol W U) (fun n => ρ₀ (n • x)) := by
  obtain ⟨_,_,_,s,hu,huP,huN,_,_,_,t,hw,hwP,hwN,he⟩ := pair
  have hj := hu.trans hw.symm
  obtain ⟨x,hx⟩ := FlagCone.exists_strict s t hG hj δ axis m nz powers full
  refine ⟨x,rayEntry s t hG δ C π admissible length ord mass hu huP huN hw hwP hwN hm x hx,?_⟩
  have hy := FlagCone.reflected s t hG hj δ he hx
  have eq : (fun n : ℕ => ρ₀ (n • x)) = (fun n : ℕ => n • ρ₀ x) := by
    funext n i
    change -conj (n • x i) = n • (-conj (x i))
    rw [map_nsmul,smul_neg]
  rw [eq]
  exact rayEntry t s hG δ C π admissible length ord mass hw hwP hwN hu huP huN hm' _ hy

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagCompact
