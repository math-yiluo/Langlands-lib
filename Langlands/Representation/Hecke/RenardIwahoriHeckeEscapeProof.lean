import Langlands.Representation.Hecke.RenardIwahoriHeckeEscapeStatement
import Langlands.Representation.Hecke.RenardIwahoriHeckeFullValuationImageProof
import Langlands.Representation.Hecke.FiniteGenerationObstructionProof
import Langlands.Representation.Hecke.IwahoriHeckeDecompositionProof

/-! # Consequences of compact support escape in Renard V.5.3 -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.Cartan Langlands.BruhatTits.SpecialCompact
open Langlands.Plancherel.RenardCartan

namespace Langlands.Hecke

set_option maxHeartbeats 1200000 in
theorem renardIwahoriHeckeEscape : RenardIwahoriHeckeEscapeStatement.{u} := by
  intro F _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro _ _ _ 𝔅 h𝔅 B ν hν x hx K₀ K hK hKK₀ hnorm hbasis F₀ hF₀ h1 haar _
    j dom Cplus a Aalg Malg S hesc
  have dec := iwahoriHeckeDecomposition F G hG 𝔅 h𝔅 ν hν x hx K hK hKK₀ hnorm hbasis F₀ hF₀.1 haar
  have htilde : tildeC0Plus B.centralizer.s F₀ dom = Cplus * F₀ :=
    hF₀.2.2.trans (congrArg (· * F₀)
      (C0Plus_eq_inter_dominant B.centralizer.s B.centralizer.bijective B.i ν))
  let cv := centralizerValuation B.centralizer.s B.centralizer.bijective
  have hone : (1 : rationalPoints B.centralizer.Z) ∈ Cplus := by
    refine ⟨Subgroup.one_mem _, ?_⟩
    intro α _
    change 0 ≤ RealTorusSpace.eval B.S α (cv 1).toAdd
    simp only [map_one, toAdd_one, map_zero, le_refl]
  have hmul : ∀ z ∈ Cplus, ∀ z' ∈ Cplus, z * z' ∈ Cplus := by
    intro z hz z' hz'
    refine ⟨Subgroup.mul_mem _ hz.1 hz'.1, ?_⟩
    intro α hα
    change 0 ≤ RealTorusSpace.eval B.S α (cv (z * z')).toAdd
    rw [map_mul, toAdd_mul, map_add]
    exact add_nonneg (hz.2 α hα) (hz'.2 α hα)
  let C : Submonoid (rationalPoints G) :=
    { carrier := j '' Cplus
      one_mem' := ⟨1, hone, map_one j⟩
      mul_mem' := by
        rintro _ _ ⟨z,hz,rfl⟩ ⟨z',hz',rfl⟩
        exact ⟨_, hmul _ hz _ hz', map_mul j z z'⟩ }
  have hprod : ∀ c ∈ C, ∀ d ∈ C, a c * a d = a (c * d) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨z',hz',rfl⟩
    rw [← map_mul]
    exact dec.2.2.1 _ hz _ hz'
  have hbad := HeckeAlgebra.Corner.finiteGenerationObstruction (rationalPoints G)
    K hK haar C S hprod hesc
  have hcontra : ¬ ∃ (n : ℕ) (D : Fin n → HeckeAlgebra.Corner haar K hK), (∀ k, D k ∈ Malg) ∧
      ∀ m ∈ Malg, m ∈ Submodule.span ℂ {y | ∃ u ∈ Aalg, ∃ k, y = u * D k} := by
    rintro ⟨n,D,_,h⟩
    exact hbad ⟨n,D,h⟩
  refine ⟨?_, ?_, hbad, ?_, ?_, ?_⟩
  · apply Algebra.adjoin_mono
    apply Set.image_mono
    apply Set.image_mono
    exact fun z hz => ⟨z, hz, 1, h1, mul_one _⟩
  · obtain ⟨n,t,ht,hs⟩ := dec.2.2.2.2.1
    refine ⟨n, fun k => a (j (t k)), fun k => ⟨_, ⟨_, htilde ▸ ht k, rfl⟩, rfl⟩, ?_⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    refine Submodule.span_mono ?_ (hs z (htilde.symm ▸ hz))
    rintro _ ⟨z',hz',k,rfl⟩
    exact ⟨_, Algebra.subset_adjoin ⟨_, ⟨z',hz',rfl⟩, rfl⟩, k, rfl⟩
  · rintro ⟨hw,hl⟩
    have hf := iwahoriHeckeSubalgebraFiniteness F G hG 𝔅 h𝔅 ν hν x hx K hK hKK₀
      hnorm hbasis F₀ hF₀.1 haar
    dsimp only at hf
    rw [htilde] at hf
    exact hcontra (hf hw hl).2
  · intro hfull
    exact hcontra (renardIwahoriHeckeFullValuationImage F G hG 𝔅 h𝔅 hfull ν hν x hx
      K hK hKK₀ hnorm hbasis F₀ hF₀ haar).2
  · intro hall
    exact hcontra (hall F G hG 𝔅 h𝔅 ν hν x hx K hK hKK₀ hnorm hbasis F₀ hF₀ haar).2

end Langlands.Hecke
