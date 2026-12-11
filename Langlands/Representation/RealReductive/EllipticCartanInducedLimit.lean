import Langlands.Representation.Archimedean.FiniteIndexRestrictedDecomposition
import Langlands.Representation.RealReductive.EllipticCartanInducedOccurrence
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesEquivalence

/-! # Finite-index induction of nondegenerate limits -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory

namespace Langlands.RealReductive

universe u v w

namespace HilbertRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} [H.Normal]

/-- The pullback of a Hilbert action along conjugation of its normal subgroup. -/
def conjNormal (τ : HilbertRepresentation.{v, w} H) (g : G) :
    HilbertRepresentation.{v, w} H where
  Space := τ.Space
  action := τ.action.comp (MulAut.conjNormal g).toMonoidHom
  continuous_action := by
    have h : Continuous (fun x : H => MulAut.conjNormal g x) := by
      apply Continuous.subtype_mk
      change Continuous (fun x : H => g * (x : G) * g⁻¹)
      fun_prop
    exact τ.continuous_action.comp (h.prodMap continuous_id)

end HilbertRepresentation

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {t : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (t →ₗ[ℝ] ℂ)}

attribute [local instance] connectedComponentNormal

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "Q" => R.zeroGroup ⧸ H

open Classical in
/-- A constituent of finite-index induction is a nondegenerate limit when
each component conjugate of the inducing representation has nondegenerate limit data. -/
theorem isNondegenerateLimit_of_inducedEmbedding
    (hI : R.IsInnerType) [Fintype Q] {τ : HilbertRepresentation.{v, w} H}
    (hU : τ.IsUnitary) (hIrr : τ.IsIrreducible)
    {δ : HilbertRepresentation.{v, w} R.zeroGroup} (hδ : δ.IsIrreducible)
    (L : δ.Space →ₗᵢ[ℂ] PiLp 2 (fun _ : Q => τ.Space))
    (hClosed : IsClosed (L.toLinearMap.range : Set (PiLp 2 (fun _ : Q => τ.Space))))
    (hL : ∀ (g : R.zeroGroup) x, L (δ.action g x) = finiteIndexInducedAction H τ.action g (L x))
    (hLimit : ∀ q : Q, let S := (R.zeroReductive hI).identityComponent
      ∃ (s : LieSubalgebra ℝ S.lieAlgebra) (lam : s →ₗ[ℝ] ℂ) (Δ : Set (s →ₗ[ℝ] ℂ)),
        S.IsLimitOfDiscreteSeries s lam Δ (τ.conjNormal q.out) ∧
        S.IsNondegenerateParameter s lam Δ) :
    (R.zeroReductive hI).IsNondegenerateLimit δ := by
  obtain ⟨n, V, hVClosed, hOrthogonal, hSpan, hVInv, hVEq⟩ :=
    isFiniteOrthogonalConjugateDecomposition_of_inducedEmbedding
      H τ.action hU hIrr (δ.action.comp (H).subtype) L hClosed
      (fun g x => hL (g : R.zeroGroup) x)
  refine ⟨hδ, n, V, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    hOrthogonal.independent hSpan, ?_⟩
  intro i
  let hinv (g : R.zeroGroup) (hg : g ∈ H) (x : δ.Space) (hx : x ∈ V i) :
      δ.action g x ∈ V i := hVInv i ⟨g, hg⟩ ⟨x, hx⟩
  obtain ⟨q, e, he⟩ := hVEq i
  obtain ⟨s, lam, Δ, hSeries, hND⟩ := hLimit q
  have hEquiv : (τ.conjNormal q.out).IsEquivalent
      (δ.subrepresentation H (V i) (hVClosed i) hinv) := by
    refine ⟨e.symm.toContinuousLinearEquiv, fun g x => ?_⟩
    apply e.injective
    change e (e.symm (τ.action (MulAut.conjNormal q.out g) x)) =
      e ⟨δ.action (g : R.zeroGroup) (e.symm x), hVInv i g (e.symm x)⟩
    exact (e.apply_symm_apply _).trans
      ((congrArg (τ.action (MulAut.conjNormal q.out g)) (e.apply_symm_apply x).symm).trans
        (he g (e.symm x)).symm)
  exact ⟨hVClosed i, hinv, s, lam, Δ,
    (R.zeroReductive hI).identityComponent.isLimitOfDiscreteSeries_of_equivalent hSeries hEquiv,
    hND⟩

open Classical in
/-- A local numerator and nondegenerate limit data for the conjugates of the
inducing representation give an ambient nondegenerate limit with the prescribed
coefficient and unitarity on its norm-one restriction for the given Hilbert norm. -/
theorem exists_induced_ellipticCartanLimit
    (hc : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan t)
    (hP : R.IsCartanPositiveSystem t P)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {τ : HilbertRepresentation.{v, w} H}
    (hU : τ.IsUnitary) (hIrr : τ.IsIrreducible)
    {Φ : (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent.zeroGroup → ℂ}
    (hΦ : let S := (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent
      IsRegularCharacterFunction τ (1 : S.splitComponent →* ℂˣ)
        ((R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype) Φ)
    {η : R.rhoCover t P →* ℂˣ} (hη : Continuous η)
    (hN : ¬ R.HasNegativeRhoCoverWeylStabilizer t P η)
    (hnum : HasPrescribedIdentityComponentCartanNumerator hc hell hP Φ η)
    (hLimit : ∀ q : Q, let S := (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent
      ∃ (s : LieSubalgebra ℝ S.lieAlgebra) (lam : s →ₗ[ℝ] ℂ) (Δ : Set (s →ₗ[ℝ] ℂ)),
        S.IsLimitOfDiscreteSeries s lam Δ (τ.conjNormal q.out) ∧
        S.IsNondegenerateParameter s lam Δ) :
    let hI := connectedRealPointsInnerType A G R hc
    ∃ (δ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
      R.IsNondegenerateLimitModuloSplit hI 1 δ ∧ IsUnitaryOnZeroGroup R δ ∧
      IsRegularCharacterFunction δ 1 μ Θ ∧ ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient t P Θ η c := by
  let hI := connectedRealPointsInnerType A G R hc
  let : Finite Q := (compactCartanIdentityComponent (R.zeroReductive hI)).2.2.1
  let : Fintype Q := Fintype.ofFinite Q
  obtain ⟨δ, L, hClosed, hL, hδU, hδIrr, hSplit, Θ, hΘ, hcoeff⟩ :=
    exists_induced_ellipticCartanCoefficient hc hell hP hHC μ hU hIrr hΦ hη hN hnum
  have hδLimit := isNondegenerateLimit_of_inducedEmbedding hI hU hIrr hδIrr L hClosed hL hLimit
  refine ⟨δ, Θ, ⟨continuous_const, ?_, hδLimit⟩, hδU, hΘ, hcoeff⟩
  intro a x
  simpa using hSplit a x

end RealReductiveGroup

end Langlands.RealReductive
