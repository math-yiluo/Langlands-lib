import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationSingleSection
import Langlands.Covering.KazhdanPatterson.KPEisensteinCenterCharacterReduction
import Langlands.Covering.CentralCoverUniformGrowthTaylor

/-! # Local regularization for compact-finite sections

The continuation hypotheses are imposed only on the sections finite under the preimage of
the archimedean standard compact subgroup. The Fréchet comparison uses just one such section.
-/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter NumberField Set Topology
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection inl)
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

/-- Regularize the continuation on compact-finite sections, without any condition on its
values on the other smooth sections. -/
theorem kpEisensteinLocalRegularizationKFinite :
    KPEisensteinLocalRegularizationKFiniteStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U S hDom hMer f hfS ν₁
  have hf := hfS.1
  have hfK := hfS.2
  let := D.adelicTopology
  have : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  obtain ⟨N, rho, hN, hrho, hgrowth⟩ := exists_kpMatrixEmbedding K r
  have hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  have hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
    (kpLinearScheme K r) hsmooth
  have hfr := isKPFrechetMeromorphic_of_compactFiniteSection K n r A D c hOpen hπ hA σ hσ ε ω l
    hchar hexp f hf hfK (fun ν => Eis ν f) U (fun ν hν => hDom ν hν f hfS) (hMer f hfS)
    rho hN hrho hsmooth hcalc
  obtain ⟨B, hν₁B, R, L, hL, F', S, hF', hF'eq⟩ := hfr ν₁
  obtain ⟨Cg, hCg, kg, hkg⟩ := hgrowth R
  obtain ⟨lb, hlb, hlbU, hlbrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  obtain ⟨meas, hmeas⟩ := exists_isCovolumeOneAdeleHaar K
  have hfgen := kpEisensteinSection_isGenuine D σ c hOpen hπ hA hσ hchar hf
  have hflat : ∀ x, IsGenuine (inl D.cocycle) ε
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f x) := by
    intro x a g
    have hpa : kpNumberFieldAdelicProjection D (inl D.cocycle a * g) =
        kpNumberFieldAdelicProjection D g := by
      rw [map_mul, kpNumberFieldAdelicProjection_inl, one_mul]
    rw [flatBorelFamily_eq_borelIwasawaHeightCharacter,
      flatBorelFamily_eq_borelIwasawaHeightCharacter, hpa, hfgen a g]
    ring
  have hgen : ∀ ν ∈ U, IsGenuine (inl D.cocycle) ε (Eis ν f) := by
    intro ν hν a g
    have h := (hMer f hfS (inl D.cocycle a * g)).eq_of_eqOn_isOpen
      ((hMer f hfS g).mul_const (ε a : ℂ)) (isOpen_setOf_isKPEisensteinDominant l)
      (nonempty_setOf_isKPEisensteinDominant l) (fun x hx _ _ => by
        have hF := isFlatBorelFamily_flatBorelFamily (kpNumberFieldAdelicProjection D) f
        change Eis x f (inl D.cocycle a * g) = Eis x f g * ε a
        rw [hDom x hx f hfS _ hF, kpEisensteinSeries_isGenuine D σ (hflat x) a g, mul_comm])
      ν hν hν
    rw [h, mul_comm]
  refine exists_localRegularization_of_frechet (kpNumberFieldAdelicProjection D) hsmooth hcalc
    rho (kpCoverRationalLift D σ) hN hrho R L coverUniformGrowthTaylor
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
    (kpCoverProjection_isCoveringMap D hOpen hπ)
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ) (inl D.cocycle) ε σ
    (range_kpCoverRationalLift D σ)
    ⟨Cg, hCg, kg, fun e => by
      have h := hkg (linearSchemeProjection (kpNumberFieldAdelicProjection D) e)
      rwa [adelicHomeomorph_linearSchemeProjection] at h⟩
    hL (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) meas hmeas lb hlb hlbU hlbrat
    (fun ν => Eis ν f) U (hMer f hfS) hgen
    ?_ hF' (fun ν hν => (hF'eq ν hν).1) hν₁B
  intro z
  obtain ⟨χ, hχ, -, hser⟩ :=
    exists_differentiable_kpEisensteinSeries_centerInclusion D c hOpen hπ hA σ hσ hchar hexp z
  refine ⟨χ, hχ, ?_⟩
  refine envelopingDerivative_eq_of_frechet (kpNumberFieldAdelicProjection D) hsmooth hcalc rho
    (kpCoverRationalLift D σ) hN hrho coverUniformGrowthTaylor
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)
    (kpCoverProjection_isCoveringMap D hOpen hπ) (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (fun ν => Eis ν f) U (hMer f hfS) hfr _ hχ (isOpen_setOf_isKPEisensteinDominant l)
    (nonempty_setOf_isKPEisensteinDominant l) ?_
  intro ν hν _
  rw [hDom ν hν f hfS _ (isFlatBorelFamily_flatBorelFamily _ f), hser ν hν f hf]
  rfl

end Langlands.KazhdanPatterson
