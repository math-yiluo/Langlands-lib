import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Representation.RealReductive.EllipticCartanInducedOccurrence

/-! # Discrete-series induction for a prescribed elliptic Cartan coefficient -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

attribute [local instance] connectedComponentNormal

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "Q" => R.zeroGroup ⧸ H

variable (R) in
/-- Square integrability of every Hilbert coefficient on the identity component
of the norm-one group, for the measure restricted from the norm-one group. -/
def HasSquareIntegrableIdentityComponentCoefficients
    (μ : Measure R.zeroGroup) (τ : HilbertRepresentation.{v, w} H) : Prop :=
  ∀ x y, MemLp (fun h => ⟪x, τ.action h y⟫_ℂ) 2 (R.zeroGroupIdentityComponentMeasure μ)

/-- The discrete-series test on the identity component implies square
integrability of every Hilbert coefficient for its restricted Haar measure. -/
theorem hasSquareIntegrableIdentityComponentCoefficients_of_discreteSeries
    (hI : R.IsInnerType) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {τ : HilbertRepresentation.{v, w} H} (hIrr : τ.IsIrreducible)
    (hτ : let S := (R.zeroReductive hI).identityComponent
      IsDiscreteSeries S τ ((R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype)) :
    R.HasSquareIntegrableIdentityComponentCoefficients μ τ := by
  let S := (R.zeroReductive hI).identityComponent
  let μH := R.zeroGroupIdentityComponentMeasure μ
  have hμH := R.isHaarMeasure_zeroGroupIdentityComponentMeasure hI μ
  have htop := R.zeroGroup_identityComponent_zeroReductive hI
  exact ((discreteSeriesHilbertCoefficients S inferInstance htop μH hμH τ hIrr).mp hτ).2

open Classical in
/-- An irreducible unitary representation with a prescribed local numerator and
square-integrable coefficients yields a discrete series modulo the split component
whose Cartan expansion contains the prescribed character. -/
theorem exists_induced_ellipticCartanDiscreteSeries
    (hc : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {τ : HilbertRepresentation.{v, w} H}
    (hU : τ.IsUnitary) (hIrr : τ.IsIrreducible)
    (hLp : R.HasSquareIntegrableIdentityComponentCoefficients μ τ)
    {Φ : (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent.zeroGroup → ℂ}
    (hΦ : let S := (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent
      IsRegularCharacterFunction τ (1 : S.splitComponent →* ℂˣ)
        ((R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype) Φ)
    {η : R.rhoCover 𝔥 P →* ℂˣ}
    (hη : Continuous η) (hN : ¬ R.HasNegativeRhoCoverWeylStabilizer 𝔥 P η)
    (hnum : HasPrescribedIdentityComponentCartanNumerator hc hell hP Φ η) :
    ∃ (δ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
      R.IsDiscreteSeriesModuloSplit μ 1 δ ∧ IsRegularCharacterFunction δ 1 μ Θ ∧
      ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 P Θ η c := by
  let hI := connectedRealPointsInnerType A G R hc
  let R₀ := R.zeroReductive hI
  let : Finite Q := (compactCartanIdentityComponent R₀).2.2.1
  let : Fintype Q := Fintype.ofFinite Q
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hI μ
  obtain ⟨δ, L, _, hL, hδU, hδIrr, hδsplit, Θ, hΘ, hcoeff⟩ :=
    exists_induced_ellipticCartanCoefficient hc hell hP hHC μ hU hIrr hΦ hη hN hnum
  have hδLp : HasLpCoefficients R δ μ 2 := by
    intro x _ y _
    exact HilbertRepresentation.memLp_coefficient_of_finiteIndexInducedEmbedding
      H τ R₀.isOpen_connectedComponentOfOne μ hLp (δ := δ.restrict R.zeroGroup) L hL x y
  have hδirr : δ.IsIrreducible :=
    (R.isIrreducible_iff_restrict hI 1 δ (fun a x => by simpa using hδsplit a x)).mpr hδIrr
  refine ⟨δ, Θ, ⟨hδirr, ⟨hδU, hδLp⟩, continuous_const, ?_⟩, hΘ, hcoeff⟩
  intro a x
  simpa using hδsplit a x

end Langlands.RealReductive.RealReductiveGroup
