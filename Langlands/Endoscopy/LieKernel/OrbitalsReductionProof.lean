import Langlands.Endoscopy.LieKernel.OrbitalVariation
import Langlands.Endoscopy.LieKernel.OrbitalsReduction
import Langlands.Endoscopy.LieKernel.OrbitalDilationProof
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Langlands.Endoscopy.LieKernel.CartanCompactnessProof
import Langlands.Endoscopy.LieKernel.CartansProof
import Langlands.Endoscopy.LieKernel.RegularLocal

/-!
# A single-test criterion for regular orbital integrals

The five clauses of `OrbitalsStatement` are equivalent to the estimate at zero
of `OrbitalOriginBoundStatement`.
-/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

namespace Kernel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}

/-- For coherent measures the normalized orbital integral is locally constant at
every regular semisimple point in the ambient Lie algebra. -/
theorem J_eventually_of_regular (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (hcoh : CoherentMeasures G P.dg P.measures) (f : SchwartzBruhat (Space G))
    {x : Space G} (hx : Regular G x) :
    ∀ᶠ y in 𝓝 x, P.J y f = P.J x f := by
  refine J_eventually CartanCompact.cartanCompactness.1 hG P hcoh f hx
    (fun v hv => RegularCartan.torus_eq_of_regular hx v hv) ?_ ?_
  · exact (RegularLocal.eventually_regular hG x hx).mono fun y h => ⟨h.1, h.2.1⟩
  · intro U hU
    exact (RegularLocal.eventually_conj_cartan hG x hx.1 U hU).mono
      fun y ⟨g, v, hv, hvU, hgv⟩ => ⟨g, ⟨v, hv⟩, hvU, hgv⟩

end Kernel

namespace OrbitalsProof

/-- Convergence, invariance, local constancy, compact support on Cartans and boundedness
of the normalized regular orbital integrals, from the bound on one Cartan subalgebra. -/
theorem orbitals_of_orbitalBound (hB : OrbitalBoundStatement.{u}) : OrbitalsStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG ψ P hcoh
  exact ⟨Kernel.converges hG P, fun f => ⟨fun g x => Kernel.J_smul P hcoh g x f,
    fun x hx => Kernel.J_eventually_of_regular hG P hcoh f hx,
    fun x hx => Kernel.J_cartan_hasCompactSupport CartanCompact.cartanCompactness.2 hG P f hx,
    Kernel.J_bounded hB hG (cartans G hG).1.some P hcoh f⟩⟩

/-- Testing a single neighbourhood of zero for each regular centralizer
characterizes the five properties of regular orbital integrals. -/
theorem orbitalsReduction : OrbitalsReductionStatement.{u} := by
  refine ⟨?_, fun h => orbitals_of_orbitalBound (OrbitalDilation.orbitalDilation h)⟩
  intro h F _ _ _ _ _ G _ _ hG ψ P hcoh x hx
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  obtain ⟨V, hVc, hVo, -⟩ := CompactOpenExhaustion.exists_subset
    (Set.univ : Set (Space G)) Filter.univ_mem
  have hV : IsClopen (V : Set (Space G)) := ⟨hVc.isClosed, hVo⟩
  obtain ⟨c, _, hc⟩ := ((h G hG ψ P hcoh).2
    (Hecke.TestFunction.characteristic hV hVc)).2.2.2
  exact ⟨V, hV, hVc, V.zero_mem, Set.univ, Filter.univ_mem, c, fun y _ hy _ => hc y hy⟩

end OrbitalsProof

end Langlands.Endoscopy.LieKernel
