import Langlands.Representation.RealReductive.CayleyCompactCentralizer
import Langlands.Representation.RealReductive.CayleyChainTerminal
import Langlands.Representation.RealReductive.CayleyChainIntegrality

/-! # Cayley descent with a common ambient parameter vector -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
set_option maxHeartbeats 3000000

section Geometry
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {x : A}

namespace RealReductiveGroup.HasAbelianCompactCentralizer

/-- Abelianness of the compact centralizer descends to the connected zero Levi. -/
theorem zeroLeviIdentityComponent (hc : R.HasAbelianCompactCentralizer x) (Q : ParabolicPair R) :
    Q.zeroLevi.identityComponent.HasAbelianCompactCentralizer x := by
  have hle : Q.zeroLevi.identityComponent.lieAlgebra ≤ R.lieAlgebra := by
    rw [Q.zeroLevi.identityComponent_lieAlgebra]
    exact fun _ hy => (Q.mem_zeroLevi_lieAlgebra.mp hy).choose
  intro Y hy hxy Z hz hxz
  have he := hc ⟨Y,hle Y.property⟩ (R.mem_realKAlgebra.mpr
    (Q.zeroLevi.identityComponent.mem_realKAlgebra.mp hy)) hxy
    ⟨Z,hle Z.property⟩ (R.mem_realKAlgebra.mpr
    (Q.zeroLevi.identityComponent.mem_realKAlgebra.mp hz)) hxz
  exact Subtype.ext (congrArg (fun y : R.lieAlgebra => (y : A)) he)

/-- A compact Cartan through `x` is the entire compact centralizer. -/
theorem mem_iff (hc : R.HasAbelianCompactCentralizer x)
    {t : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan t) (X : t)
    (hx : ((X : R.lieAlgebra) : A) = x) (Z : R.lieAlgebra) :
    Z ∈ t ↔ Z ∈ R.realKAlgebra ∧ Commute x (Z : A) := by
  subst x
  obtain ⟨D,hD,-⟩ := R.exists_isDominant_positiveRootsOf ht 0
  have hp : R.IsPositiveSystem t (R.positiveRootsOf t D) := ⟨D,hD,rfl⟩
  exact ⟨fun hz => ⟨ht.2 hz,R.commute_of_mem_cartan ht.1 X.property hz⟩,
    fun hz => R.mem_cartan_of_commute_of_compactRegular ht hp (hc.regular ht) hz.1
      (Subtype.ext (sub_eq_zero.mpr hz.2.eq))⟩

theorem cartan_eq (hc : R.HasAbelianCompactCentralizer x)
    {s t : LieSubalgebra ℝ R.lieAlgebra} (hs : R.IsCompactCartan s) (ht : R.IsCompactCartan t)
    (X : s) (hx : ((X : R.lieAlgebra) : A) = x) (Y : t) (hy : ((Y : R.lieAlgebra) : A) = x) :
    s = t := by
  ext Z
  exact (hc.mem_iff hs X hx Z).trans (hc.mem_iff ht Y hy Z).symm
end RealReductiveGroup.HasAbelianCompactCentralizer

namespace ParabolicPair.RankOneCayleyChart
open private central_action_of_eigenvector from
  Langlands.Representation.RealReductive.CayleyWallConstituent
variable {Q : ParabolicPair R} (D : Q.RankOneCayleyChart)
local notation "T" => D.C.inverseCayleyCartan (And.left D.hh)
local notation "B" => Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra D.h
local notation "hB" => Q.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra D.hh D.hQ
local notation "K" => Q.zeroLevi.identityComponent
local notation "t₀" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "E" => Q.zeroLevi.identityComponentCartanFormEquiv B
local notation "J" => D.C.wallParameterLift D.hh D.hα D.ht Q D.hQ
local notation "β" => D.C.inverseCayleyRoot (And.left D.hh)
local notation "c₀" => D.C.wallLeviSign D.hh D.ht Q D.hQ

/-- Lifting a form by zero on the normal preserves its ambient dual vector. -/
theorem wallParameterLift_vector (p : B →ₗ[ℝ] ℂ) :
    ((R.corootVector T (J p) : R.lieAlgebra) : A) =
    ((Q.zeroLevi.corootVector B p : Q.zeroLevi.lieAlgebra) : A) := by
  rw [D.C.corootVector_wallLeviForm D.hh D.hα D.ht Q D.hQ
    (D.C.wallParameterLift_normal D.hh D.hα D.ht Q D.hQ p),
    D.C.wallLeviForm_wallParameterLift, D.C.wallLeviTangent_val]

variable [ConnectedSpace G]

/-- At the last step compact regularity and regularity of the inducing
parameter force the Cayley root pair to exhaust the singular roots. -/
theorem terminal_chain (hR : R.IsConnectedRealPoints)
    (σ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup)
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries σ)
    [MeasurableSpace G] {μ : Measure Q.zeroLevi.zeroGroup} {p : B →ₗ[ℝ] ℂ}
    (hp : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ σ B p)
    (hc : R.HasAbelianCompactCentralizer ((Q.zeroLevi.corootVector B p : Q.zeroLevi.lieAlgebra) : A))
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action c₀ z = D.C.corootParitySign • z) :
    Q.HasSignedCayleyChain σ 0 T (J p) 1 := by
  rw [← D.wallParameterLift_vector] at hc
  have hr := (isRegularOnCompactRoots_iff_abelianCompactCentralizer D.ht).mpr hc
  have hz := D.C.rootPairing_wallParameterLift D.hh D.hα D.ht Q D.hQ p
  have hsing : R.IsSingularOnlyAt (J p) β := by
    intro γ hg hs
    by_cases heq : β = γ
    · exact Or.inl heq.symm
    by_cases hn : β + γ = 0
    · exact Or.inr (eq_neg_of_add_eq_zero_left (by rwa [add_comm] : γ + β = 0))
    have horth := hr.orthogonal D.ht (D.C.inverseCayleyRoot_isNoncompact D.hh).1.1.1 hg hz hs heq hn
    exfalso
    refine D.C.wallParameterLift_regular_on_orthogonal D.hh D.hα D.ht Q D.hQ μ hp γ hg ?_ hs
    rw [← D.C.corootGenerator_inverseCayleyRoot D.hh D.ht, compactCartanCorootGenerator,
      map_smul, horth, smul_zero]
  have hu : Q.IsBasicData σ 0 := ⟨Q.isCuspidal_of_hasCompactCartan ⟨_,hB⟩,.inl hd⟩
  apply D.C.hasSignedCayleyChain_of_negativeCorootRoots D.hh D.hα D.ht Q D.hQ hR hd hp
  · exact (D.C.isSingularOnlyAt_wallParameterLift_iff D.hh D.hα D.ht Q D.hQ
      R.isInnerType_of_connectedSpace (Q.zeroLevi.isRegularParameter_of_connectedDiscreteSeriesParameter
        Q.zeroLevi_zeroGroup_eq_top μ hB hp)).mp hsing
  · exact central_action_of_eigenvector σ hd.1 hu.isUnitary
      (D.C.wallLeviSign_mem_center D.hh D.ht Q D.hQ) he

variable (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
local notation "U" => Q.zeroLeviParabolic P hle
local notation "σ₀" => Q.zeroLeviParabolicCoefficient P hle
local notation "m" => D.C.innerWallSign D.hh D.ht Q D.hQ U

/-- The coroot sign as an element of the original inducing Levi. -/
def inducingSign : P.zeroLeviSubgroup :=
  Q.zeroLeviParabolicCoefficientEquiv P hle ((U).compactLeviToZeroLevi m)

/-- A chain in the connected Levi can be used at this wall once the two
compact Cartans contain the same ambient vector. -/
theorem extend_chain (hR : R.IsConnectedRealPoints)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action (D.inducingSign P hle) z = D.C.corootParitySign • z)
    (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
    (hτ : (U).IsComponentConstituent (σ₀ σ) τ)
    (hc : R.HasAbelianCompactCentralizer x) (hx : ∃ X : B, ((X : Q.zeroLevi.lieAlgebra) : A) = x)
    {s : LieSubalgebra ℝ Q.zeroLevi.identityComponent.lieAlgebra} {lam : s →ₗ[ℝ] ℂ} {n : ℕ}
    (hs : (U).componentPair.HasSignedCayleyChain τ 0 s lam n)
    (hl : (((K).corootVector s lam : (K).lieAlgebra) : A) = x) :
    ∃ p : T →ₗ[ℝ] ℂ, P.HasSignedCayleyChain σ 0 T p (n + 1) ∧
      ((R.corootVector T p : R.lieAlgebra) : A) = x := by
  obtain ⟨X,hX⟩ := hx
  have hK := hc.zeroLeviIdentityComponent Q
  have ht := (HasSignedCayleyChain.hasLimitSumAt.{u,v,w,w} hs).1
  have eq : s = t₀ := hK.cartan_eq ht (Q.zeroLevi.isCompactCartan_identityComponentCartanSubalgebra hB)
    _ hl (Q.zeroLevi.identityComponentCartanEquiv B X) hX
  subst s
  obtain ⟨p,rfl⟩ := (E).surjective lam
  rw [Q.zeroLevi.corootVector_identityComponentCartanFormEquiv B (And.left hB)] at hl
  have hv : ((R.corootVector T (J p) : R.lieAlgebra) : A) = x := (D.wallParameterLift_vector p).trans hl
  refine ⟨J p,?_,hv⟩
  have hr : R.IsRegularOnCompactRoots (J p) :=
    (isRegularOnCompactRoots_iff_abelianCompactCentralizer D.ht).mpr (hv.symm ▸ hc)
  exact D.C.hasSignedCayleyChain_wallParameterLift D.hh D.ht Q D.hQ P hle σ 0 τ hR D.hα hd
    (fun _ => rfl) hclosed (fun _ => rfl) p hr (c := D.inducingSign P hle) rfl he hτ hs
end ParabolicPair.RankOneCayleyChart
end Geometry

namespace ParabolicPair

/-- A descent through rank-one charts at a fixed matrix `x`. At each step
there is a parity eigenvector, and at each nonterminal step an irreducible
constituent of the coefficient on the component pair is specified. Only
the last step uses a discrete series parameter. -/
inductive HasCayleyDescent : {G : Type v} → [Group G] → [TopologicalSpace G] →
    [IsTopologicalGroup G] → {R : RealReductiveGroup A G} → (P : ParabolicPair R) →
    HilbertRepresentation.{v,w} P.zeroLeviSubgroup → A → ℕ → Prop where
  | single {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      {R : RealReductiveGroup A G} [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
      (Q : ParabolicPair R) (D : Q.RankOneCayleyChart)
      (σ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup)
      (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries σ)
      [MeasurableSpace G] (μ : Measure Q.zeroLevi.zeroGroup)
      (p : Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra D.h →ₗ[ℝ] ℂ)
      (hp : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ σ
        (Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra D.h) p)
      (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action (D.C.wallLeviSign D.hh D.ht Q D.hQ) z =
        D.C.corootParitySign • z) :
      HasCayleyDescent Q σ ((Q.zeroLevi.corootVector
        (Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra D.h) p : Q.zeroLevi.lieAlgebra) : A) 1
  | step {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      {R : RealReductiveGroup A G} [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
      (Q : ParabolicPair R) (D : Q.RankOneCayleyChart)
      (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
      (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
      (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
      (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
      (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action (D.inducingSign P hle) z = D.C.corootParitySign • z)
      (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
      (hτ : (Q.zeroLeviParabolic P hle).IsComponentConstituent (Q.zeroLeviParabolicCoefficient P hle σ) τ)
      {x : A} (hx : ∃ X : Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra D.h,
        ((X : Q.zeroLevi.lieAlgebra) : A) = x) {n : ℕ}
      (hs : HasCayleyDescent (Q.zeroLeviParabolic P hle).componentPair τ x n) :
      HasCayleyDescent P σ x (n + 1)

namespace HasCayleyDescent
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {x : A} {n : ℕ}

/-- Only the initial group needs a centralizer test. The same vector
serves at every intermediate wall. -/
theorem hasSignedCayleyChain (h : P.HasCayleyDescent σ x n) (hc : R.HasAbelianCompactCentralizer x) :
    ∃ (t : LieSubalgebra ℝ R.lieAlgebra) (lam : t →ₗ[ℝ] ℂ),
      P.HasSignedCayleyChain σ 0 t lam n ∧ ((R.corootVector t lam : R.lieAlgebra) : A) = x := by
  induction h with
  | single hR Q D σ hd μ p hp he =>
    exact ⟨_,_,D.terminal_chain hR σ hd hp hc he,D.wallParameterLift_vector p⟩
  | step hR Q D P hle σ hd hclosed he τ hτ hx hs ih =>
    obtain ⟨s,lam,hchain,hl⟩ := ih (hc.zeroLeviIdentityComponent Q)
    exact ⟨_,D.extend_chain P hle hR σ hd hclosed he τ hτ hc hx hchain hl⟩

/-- For real, strongly orthogonal singular systems the descent supplies
the Hilbert decomposition with the singular coroot data. -/
theorem hasCayleyDecomposition (h : P.HasCayleyDescent σ x n)
    {s : LieSubalgebra ℝ R.lieAlgebra} (hs : R.IsThetaStableCartan s) {m : ℕ}
    (α : Fin m → s →ₗ[ℝ] ℂ) (hreal : ∀ i, R.IsRealCartanRoot s (α i))
    (horth : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots s (α i) (α j))
    (X : s) (hx : ((X : R.lieAlgebra) : A) = x)
    (hcov : ∀ β, R.IsCartanRoot s β → β X = 0 → ∃ i, β = α i ∨ β = -α i) :
    P.HasCayleyDecomposition σ 0 := by
  subst x
  obtain ⟨_,_,hc,-⟩ := h.hasSignedCayleyChain
    (hasAbelianCompactCentralizer_of_real_roots hs α hreal horth X hcov)
  exact hc.hasCayleyDecomposition
end HasCayleyDescent
end ParabolicPair
end Langlands.RealReductive
