import Langlands.BushnellKutzko.LayerFlagRefinement
import Langlands.BushnellKutzko.LatticeRefinementBounds
import Langlands.BushnellKutzko.PositiveZeroSplitType
import Langlands.BushnellKutzko.PureStratumApproximationImprovementSteps
import Langlands.BushnellKutzko.PureStratumApproximationMoyTransport

/-! # Refining a simple stratum of level zero at a noncuspidal layer -/

open ValuativeRel IsLocalRing

noncomputable section

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

set_option maxHeartbeats 1600000 in
/-- **The refined order in the noncuspidal case of BK93 (8.1.5)**, printed p. 269. Let
`S = [𝔄, n, 0, β]` be a simple stratum, `E = F[β]` and `𝓛_E` the `𝔬_E`-lattice chain of
`𝔅 = 𝔄 ∩ End_E(V)`, with bases `c` of its layers. For a layer `i₀` and a block shape `B` of its
rank whose standard parabolic over `k_E` is proper, there is a simple stratum
`T = [𝔄', n', 0, β]` with the same element, a lattice chain of larger period containing every
lattice of `S`, and `n' / e(𝔄') = n / e(𝔄)`, such that `U(𝔄') ⊆ U(𝔄)`, `U^1(𝔄) ⊆ U^1(𝔄')`, and
every `u ∈ U(𝔅)` whose image lies in `U^1(𝔄')` acts trivially on every layer other than the
`i₀`-th and on the `i₀`-th layer by an element of the unipotent radical of the parabolic of
`B`. -/
theorem exists_zeroDepth_parabolicRefinement (S : Stratum 𝒪[F] F V) (hS : S.IsSimple)
    (hr : S.r = 0) :
    let E := elementAlgebra S.b
    letI : Field E := hS.1.1.fst.toField
    haveI : FiniteDimensional F V := S.chain.finiteDimensional
    letI : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
    haveI := subfieldIntegers_isDiscreteValuationRing F E
    let L_E := S.chain.subfieldChain E hS.1.1.snd
    ∀ {d : Fin L_E.period → ℕ}
      (c : ∀ i, Module.Basis (Fin (d i)) (ResidueField (subfieldIntegers F E))
        (L_E.Layer (i : ℕ)))
      (i0 : Fin L_E.period) (B : GeneralLinear.BlockShape (d i0)),
      B.parabolic (ResidueField (subfieldIntegers F E)) ≠ ⊤ →
      ∃ T : Stratum 𝒪[F] F V, T.IsSimple ∧ T.r = 0 ∧ T.b = S.b ∧
        S.chain.period < T.chain.period ∧ T.n * S.chain.period = S.n * T.chain.period ∧
        (∀ i, ∃ j, T.chain.lattice j = S.chain.lattice i) ∧
        T.chain.unitFiltration 0 ≤ S.chain.unitFiltration 0 ∧
        S.chain.unitFiltration 1 ≤ T.chain.unitFiltration 1 ∧
        ∀ u : L_E.unitFiltration 0,
          ((S.chain.relativeUnitFiltrationEquiv hS.1.1.snd (adjoin_elementGenerator S.b) 0 u :
            (Module.End F V)ˣ)) ∈ T.chain.unitFiltration 1 →
          (∀ i, i ≠ i0 → L_E.layerReduction c u i = 1) ∧
          L_E.layerReduction c u i0 ∈
            B.unipotentSubgroup (ResidueField (subfieldIntegers F E)) := by
  intro E
  let _ : Field E := hS.1.1.fst.toField
  have _ : FiniteDimensional F V := S.chain.finiteDimensional
  have _ : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  have _ := subfieldIntegers_isDiscreteValuationRing F E
  intro L_E d c i0 B hB
  have hl : 1 < B.length := B.one_lt_length_of_parabolic_ne_top _ hB
  refine (L_E.exists_refinement_layerReduction c i0 B hl).elim fun M hM => ?_
  have hMp := hM.1
  have hMlat := hM.2.2.1
  have hMred := hM.2.2.2
  refine (PureApproximation.exists_simple_of_normalized S hS
    (subfieldEmbedding_elementGenerator S.b hS.1.1.fst) (adjoin_elementGenerator S.b)
    (PureApproximation.liftChain M) (PureApproximation.liftChain_normalized M) (ρ := 0)
    (by simp [hr])).elim fun T hTall => ?_
  have hTc := hTall.1
  have hlat : ∀ i, ∃ j, T.chain.lattice j = S.chain.lattice i := by
    intro i
    refine (hMlat i).elim fun j hj => ⟨j, ?_⟩
    rw [hTc]
    apply SetLike.coe_injective
    change (M.lattice j : Set V) = _
    rw [hj]
    rfl
  have hU := LatticeChain.refinement_unitFiltration_bounds hlat
  have hper : S.chain.period < T.chain.period := by
    refine (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).elim fun π hπ => ?_
    have h1 : S.chain.period = (PureApproximation.liftChain L_E).period :=
      PureApproximation.period_eq_of_coe_lattice_eq S.chain (PureApproximation.liftChain L_E)
        (fun _ => rfl) hπ hπ rfl
    rw [hTc, PureApproximation.liftChain_period, hMp, h1, PureApproximation.liftChain_period]
    have := PureApproximation.subfieldRamificationIndex_pos' (F := F) (E := E)
    nlinarith
  refine ⟨T, hTall.2.2.2.1, hTall.2.1, hTall.2.2.1, hper, by rw [hTc]; exact hTall.2.2.2.2, hlat,
    hU.1, hU.2, fun u hu => hMred u ?_⟩
  have h := hu.2.2
  rw [hTc] at h
  intro i v hv
  exact h i v hv
end Langlands.BushnellKutzko
