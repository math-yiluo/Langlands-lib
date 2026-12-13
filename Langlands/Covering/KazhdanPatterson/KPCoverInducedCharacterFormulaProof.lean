import Langlands.Covering.KazhdanPatterson.CoverInducedModulus

/-! # Character values of normalized induction on a finite central cover of GL -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective projection_sectionMap sectionMap)
open CoverInduced BaseChange.TwistedVanDijk BaseChange.TwistedLocalDescent

attribute [local instance] trivialCoefficientAction

universe u v

set_option maxHeartbeats 1500000 in
/-- The induced character formula for the locally split finite central cover. -/
theorem kpCoverInducedCharacterFormula : KPCoverInducedCharacterFormulaStatement.{u,v} := by
  intro F _ _ _ _ n hn r _ B σ D ε τ
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := LocalFieldTopology.generalLinear_nonarchimedean F r
  have := D.nonarchimedeanGroup
  have : Finite (projection σ).ker := finite_ker_projection σ hn
  have : SecondCountableTopology σ.Extension := D.secondCountableTopology (projection_surjective σ)
  let T := kpParabolicTriple σ D hn B
  have : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  have : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  intro hτ γ hγ x hx l m hm g hg a ha
  let K := (integralGL F r).comap (projection σ)
  have hq := isProperMap_projection σ D hn
  have hK : IsCompact (K : Set σ.Extension) := hq.isCompact_preimage (isCompact_integralGL r)
  have ho : IsOpen (K : Set σ.Extension) := (isOpen_integralGL r).preimage D.continuous_projection
  have hi : ∀ y : σ.Extension, ∃ p ∈ T.P, ∃ k ∈ K, y = p * k :=
    lift_factorization (projection σ) (projection_surjective σ) (B.parabolic F) (integralGL F r)
      (exists_parabolic_mul_integralGL B)
  let t (j : Fin l) := sectionMap σ (g j)
  let d (j : Fin l) : T.M := ⟨(t j)⁻¹ * x * t j, by
    refine ⟨m j,?_⟩
    unfold t
    rw [map_mul, map_mul, map_inv, projection_sectionMap, hx, hg]⟩
  let δ (p : T.P) : ℝ := parabolicHalfModulusNNReal B (subProj (projection σ) (B.parabolic F) p)
  have hp : Continuous T.projection := continuous_kpParabolicTriple_projection σ D hn B
  have hδ : IsLocallyConstant fun p => (δ p : ℂ) := by
    have he : (fun p => (δ p : ℂ)) = fun p => (T.halfModulus (T.projection p) : ℂ) :=
      funext fun p => (half_modulus σ D hn B p).symm
    rw [he]
    apply Induction.isLocallyConstant_of_mul_right (T.halfModulus.ker.comap T.projection)
      (T.isOpen_ker_halfModulus.preimage hp)
    intro p z hz
    change T.halfModulus (T.projection z) = 1 at hz
    rw [map_mul, map_mul, hz, mul_one]
  let ρ := kpInducingRepresentation σ D hn B τ.obj
  have hρ : IsAdmissible ρ := isAdmissible_kpInducingRepresentation σ D hn B τ.obj hτ
  have hπ : IsAdmissible (Induction.smoothInduced T.P ρ) :=
    isAdmissible_kpNormalizedInduction σ D hn B ε τ hτ
  have hact (p : T.P) (v : τ.obj) : ρ p v = (δ p : ℂ) • τ.obj.representation (T.projection p) v := by
    change ((1 : ℂ) * (T.halfModulus (T.projection p) : ℂ)) • τ.obj.representation (T.projection p) v = _
    rw [one_mul, half_modulus σ D hn B]
  exact induced_value T hp K hK ho hi (τ := τ.obj.representation) hτ hρ hπ δ hδ hact
    x t d (fun _ => rfl) a (fun j => BaseChange.relativeDiscriminantWeight B (m j)) ha
    (cover_mass B (projection σ) hq D.isOpenMap_projection (projection_surjective σ)
      σ.ker_projection_le_center hγ hm g hg x hx t (fun j => projection_sectionMap σ (g j)))

end Langlands.KazhdanPatterson
