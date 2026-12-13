import Langlands.Representation.RealReductive.AdmissibleUnitaryFiniteVectorProjection
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeIrreducibleAdmissible
import Langlands.Representation.RealReductive.Bridge.IsometricTransport
import Langlands.Representation.RealReductive.DiscreteSeriesInducingConstituent
import Langlands.Representation.RealReductive.HarishChandraHilbertIrreducibility
import Langlands.Representation.RealReductive.HilbertEmbeddingFromParabolicEvaluation

/-! # Discrete-series induction from an evaluation in the regular model -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Analysis Langlands.Archimedean
open scoped TensorProduct

universe u v w z

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "HC" => harishChandraSpace

/-- A nonzero parabolic evaluation into an admissible unitary subrepresentation
of the regular representation yields an embedding induced from discrete series. -/
def DiscreteSeriesFromRegularEvaluationStatement : Prop :=
  R.IsInnerType → P.zeroLevi.IsInnerType →
  (∀ [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup],
    DiscreteSeriesExistenceStatement.{u, v, w} P.zeroLevi) →
  ∀ [SecondCountableTopology P.zeroLeviSubgroup]
    [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
    (μ : Measure P.zeroLeviSubgroup) [μ.IsHaarMeasure] [SFinite μ]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant],
    ∀ (π : HilbertRepresentation.{v, w} G) (σ : HilbertRepresentation.{v, z} P.zeroLeviSubgroup)
      (ν : P.ComplexDual),
      π.IsIrreducible → π.IsUnitary → σ.IsUnitary →
      IsAdmissibleLC σ.action P.zeroLevi.maximalCompact →
      (∀ X : P.splitPart, (ν X).re = 0) →
      ∀ J : σ.Space →ₗᵢ[ℂ] Lp ℂ 2 μ,
        (∀ g x, J (σ.action g x) = compactRightRegular μ g (J x)) →
        ∀ S : HC R π.toFrechet →ₗ[ℂ] HC P.zeroLevi σ.toFrechet, S ≠ 0 →
        (∀ (k : P.zeroLevi.maximalCompact) (y : HC R π.toFrechet),
          S (harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y) =
            harishChandraKAction P.zeroLevi σ.toFrechet k (S y)) →
        (∀ (X : P.zeroLevi.lieAlgebra) (y : HC R π.toFrechet),
          S (harishChandraLieAction R π.toFrechet
            ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra X) y) =
            harishChandraLieAction P.zeroLevi σ.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] X) (S y)) →
        (∀ (X : P.splitPart) (y : HC R π.toFrechet),
          S (harishChandraLieAction R π.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y) =
            (ν X + (P.rho X : ℂ)) • S y) →
        (∀ (X : R.lieAlgebra), (X : 𝔸) ∈ P.nilradical →
          ∀ y, S (harishChandraLieAction R π.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0) →
        ∃ δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup,
          P.IsCuspidal ∧ P.zeroLevi.IsIrreducibleDiscreteSeries δ ∧ δ.IsUnitary ∧
          ∃ e : π.Space →ₗᵢ[ℂ] (P.normalizedInduction δ ν).Space, ∀ g y,
            e (π.action g y) = (P.normalizedInduction δ ν).action g (e y)

set_option maxHeartbeats 1300000 in
theorem discreteSeriesFromRegularEvaluation :
    DiscreteSeriesFromRegularEvaluationStatement.{u, v, w, z} P := by
  intro hR hM hExist _ _ _ μ _ _ _ _ π σ ν hi hu hσ hadm hν J hJ S hS hK hLie hSplit hNil
  obtain ⟨y, hy⟩ : ∃ y, S y ≠ 0 := by
    by_contra! h
    exact hS (LinearMap.ext h)
  let x : σ.Space := (S y).val
  have hx : x ≠ 0 := fun h => hy (Subtype.ext h)
  obtain ⟨δ₀, j, Q, hi₀, hu₀, hxQ, hj, hQ, _⟩ :=
    admissibleUnitaryFiniteVectorProjection σ P.zeroLevi.maximalCompact hσ hadm x hx
      (HarishChandraSpace.kFinite (S y).property)
  let : TopologicalSpace.SeparableSpace δ₀.Space := δ₀.separableSpace_of_isIrreducible hi₀
  obtain ⟨δ, e, he⟩ := HilbertRepresentation.exists_lift.{v, z, w} δ₀
  have hiδ : δ.IsIrreducible := IsTopologicallyIrreducible.of_linearIsometryEquiv e he hi₀
  have huδ : δ.IsUnitary := by
    intro g a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [← he, ← he, e.inner_map_map, hu₀, e.inner_map_map]
  let jδ : δ.Space →ₗᵢ[ℂ] σ.Space := j.comp e.symm.toLinearIsometry
  have hjδ (g : P.zeroLeviSubgroup) (a : δ.Space) :
      jδ (δ.action g a) = σ.action g (jδ a) := by
    obtain ⟨a, rfl⟩ := e.surjective a
    change j (e.symm (δ.action g (e a))) = σ.action g (j (e.symm (e a)))
    rw [← he, e.symm_apply_apply, e.symm_apply_apply, hj]
  let Qδ : σ.Space →L[ℂ] δ.Space := e.toContinuousLinearEquiv.toContinuousLinearMap.comp Q
  have hQδ (g : P.zeroLeviSubgroup) (a : σ.Space) :
      Qδ (σ.action g a) = δ.action g (Qδ a) := by
    change e (Q (σ.action g a)) = δ.action g (e (Q a))
    rw [hQ, he]
  let F := harishChandraMapOfIntertwiner P.zeroLevi (π := σ.toFrechet) (σ := δ.toFrechet) Qδ hQδ
  let Sd := F.comp S
  have hSd : Sd ≠ 0 := by
    intro h
    apply hxQ
    apply e.injective
    change (Sd y).val = e 0
    rw [h, LinearMap.zero_apply, map_zero]
    rfl
  have hadmδ : IsAdmissibleLC δ.action P.zeroLevi.maximalCompact :=
    isAdmissible_of_linearIsometry jδ hjδ hadm
  have hind := P.hilbertEmbeddingFromParabolicEvaluation hR π δ ν hi hu huδ hadmδ hν Sd hSd
    (fun k a => by
      change F (S _) = _
      rw [hK]
      exact harishChandraMapOfIntertwiner_k P.zeroLevi (π := σ.toFrechet) (σ := δ.toFrechet)
        Qδ hQδ k (S a))
    (fun X a => by
      change F (S _) = _
      rw [hLie]
      exact harishChandraMapOfIntertwiner_lie P.zeroLevi (π := σ.toFrechet) (σ := δ.toFrechet)
        Qδ hQδ _ (S a))
    (fun X a => by
      change F (S _) = _
      rw [hSplit, map_smul]
      rfl)
    (fun X hX a => by
      change F (S _) = 0
      rw [hNil X hX, map_zero])
  let pieces : Fin 1 → HilbertRepresentation.{v, w} P.zeroLeviSubgroup := fun _ => δ
  have hsum : δ.IsOrthogonalSumOf pieces := by
    refine ⟨fun _ => LinearIsometry.id, fun _ => ⟨hiδ, fun _ _ => rfl⟩, ?_, ?_⟩
    · intro a b hab
      exact (hab (Subsingleton.elim a b)).elim
    · intro a
      exact ⟨fun _ => a, by simp only [Fin.sum_univ_one, LinearIsometry.id_apply]⟩
  obtain ⟨i, h⟩ := discreteSeriesInducingConstituent P hR hM hExist μ δ huδ (J.comp jδ)
    (fun g a => by
      change J (jδ (δ.action g a)) = compactRightRegular μ g (J (jδ a))
      rw [hjδ, hJ])
    pieces hsum ν hν π hi hu hind
  exact ⟨pieces i, h⟩

end Langlands.RealReductive.ParabolicPair
