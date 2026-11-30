import Langlands.Representation.Hecke.RenardIwahoriHeckeFullValuationImageStatement
import Langlands.Representation.Hecke.IwahoriDominantCentralizerContractionProof
import Langlands.Representation.Hecke.IwahoriHeckeSubalgebraFinitenessProof
import Langlands.Representation.Plancherel.RenardDominantValuation

/-! # Hecke subalgebra finiteness from the full split valuation image -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.Cartan Langlands.BruhatTits.SpecialCompact
open Langlands.Plancherel.RenardCartan

namespace Langlands.Hecke

set_option maxHeartbeats 600000 in
theorem renardIwahoriHeckeFullValuationImage :
    RenardIwahoriHeckeFullValuationImageStatement.{u} := by
  intro F _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro _ _ _ 𝔅 h𝔅 B hfull ν hν x hx K₀ K hK hKK₀ hnorm hbasis F₀ hF₀ haar _
    j Cplus a Aalg Malg
  have hKnorm : K₀ ≤ Subgroup.normalizer (K : Set (rationalPoints G)) := by
    intro k₀ hk₀
    apply Subgroup.mem_normalizer_iff.mpr
    intro k
    refine ⟨hnorm k₀ hk₀ k, ?_⟩
    intro hk
    simpa [mul_assoc] using hnorm k₀⁻¹ (K₀.inv_mem hk₀) (k₀ * k * k₀⁻¹) hk
  have hpos := iwahoriDominantCentralizerContraction F G B ν x K.toSubgroup hν hKnorm hfull
    (hbasis ∅ (Set.empty_subset _))
  have hsub : j '' tildeC0Plus B.centralizer.s F₀ (parahoricDominantSet B ν) ⊆
      j '' parahoricDominantSet B ν := Set.image_mono Set.inter_subset_right
  have hfin := iwahoriHeckeSubalgebraFiniteness F G hG 𝔅 h𝔅 ν hν x hx K hK hKK₀
    hnorm hbasis F₀ hF₀.1 haar
    (fun g hg => hpos.1 g (hsub hg)) (fun g hg => hpos.2 g (hsub hg))
  have htilde : tildeC0Plus B.centralizer.s F₀ (parahoricDominantSet B ν) = Cplus * F₀ :=
    hF₀.2.2.trans (congrArg (· * F₀)
      (C0Plus_eq_inter_dominant B.centralizer.s B.centralizer.bijective B.i ν))
  let M := Algebra.adjoin ℂ (a '' (j '' tildeC0Plus B.centralizer.s F₀ (parahoricDominantSet B ν)))
  have hM : M = Malg := congrArg (fun S => Algebra.adjoin ℂ (a '' (j '' S))) htilde
  change Aalg ≤ M ∧
    ∃ (n : ℕ) (D : Fin n → HeckeAlgebra.Corner haar K hK), (∀ k, D k ∈ M) ∧
      ∀ m ∈ M, m ∈ Submodule.span ℂ {y | ∃ u ∈ Aalg, ∃ k, y = u * D k} at hfin
  exact hM ▸ hfin

end Langlands.Hecke
