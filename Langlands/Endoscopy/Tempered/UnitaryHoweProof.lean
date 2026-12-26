import Langlands.Endoscopy.Tempered.UnitaryHoweStatement
import Langlands.Endoscopy.Tempered.UnitaryNilContractionProof
import Langlands.Endoscopy.Tempered.SplitHoweProof

/-! # Shell descent for unitary characters -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe v

namespace Tempered

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance baseNorm : NontriviallyNormedField F := LocalGalois.localNormedField F

open scoped Matrix.Norms.Operator in
/-- A compact open Lie lattice with contraction and bracket lifts supplies
the shell hypothesis for the local Fourier bounds in matrix groups. -/
theorem matrixShell {E : Type} [NormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsModuleTopology F E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E))
    [DistribMulAction G Y] [SMulCommClass G F Y] [ContinuousSMul G Y]
    [IsModuleTopology F Y] [LocallyCompactSpace G]
    (act : ∀ (g : G) (x : Y), (g • x).val = g.val.val * x.val * (g.val⁻¹).val)
    (e : OpenPartialHomeomorph Y G) (h₀ : 0 ∈ e.source) (h₁ : e 0 = 1)
    (he : ∀ x ∈ e.source, (e x).val.val = NormedSpace.exp x.val)
    (L : AddSubgroup Y) (ho : IsOpen (L : Set Y)) (hc : IsCompact (L : Set Y))
    (contract : ∀ p : Fˣ, Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
      ∀ x : Y, x ∈ L → IsNilpotent x.val →
        ∃ g : G, p⁻¹ • g • x ∈ L ∧
          ∀ s : Y, s ∈ L → ∃ u y : Y, u - g⁻¹ • s ∈ L ∧
            u.val = y.val * x.val - x.val * y.val)
    (p : Fˣ) (R : ℕ → Distribution Y) :
    let N := {x : Y | IsNilpotent x.val}
    Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
    LatticeInvariance G R → ConicVanishing p N R → LocalHoweBounds N R := by
  intro N hp hi hv
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let : @CompleteSpace (Matrix ι ι E) Matrix.linftyOpNormedRing.toUniformSpace :=
    FiniteDimensional.complete F (Matrix ι ι E)
  obtain ⟨_, χ, hχ, -, hN⟩ := Generic.nilpotentFiber F G Y act
  have hn : IsClosed N := by
    unfold N
    rw [← hN]
    exact isClosed_singleton.preimage hχ
  refine shellDescent p N L L ho hc R hp hn hc ho L.zero_mem hi hv ?_
  refine tangentAverage p N L L ho hc hp ho smul_add ?_
  intro x hx hnil
  obtain ⟨g,hg,ht⟩ := contract p hp x hx.1 hnil
  refine ⟨g,hg,fun s hs => ?_⟩
  obtain ⟨u,y,hu,heq⟩ := ht s hs
  let ρ : G →* Matrix ι ι E := (Units.coeHom _).comp G.subtype
  have hρ : Continuous ρ := Units.continuous_val.comp continuous_subtype_val
  exact ⟨u, hu, exponentialDirection Y.subtype ρ e Topology.IsEmbedding.subtypeVal
    hρ h₀ h₁ he act p hp y x u heq⟩

end Tempered

namespace UnitaryRegular
open Generic QuasiSplitUnitary Tempered Tempered.TraceCartan

set_option maxHeartbeats 1000000 in
theorem unitaryHowe : UnitaryHoweStatement.{v} := by
  intro F _ _ _ _ _ a _ n G Y e β h₀ h₁ he hb
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let := LocalField.FiniteExtension.ultrametric F (Extension a)
  let := unitaryLinearAdjoint a n
  intro _ _ _ _ _ _ _ _ _ μ _ _ ψ hs hn dY t V _ _ π hπ Q ht hir hQ
  let : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
  let : ProperSpace (Extension a) := FiniteDimensional.proper F (Extension a)
  let O := (NormedField.valuation (K := Extension a)).integer
  let M := O.matrix (n := Fin n)
  let L := M.toAddSubgroup.comap Y.subtype.toAddMonoidHom
  have hO : (O : Set (Extension a)) = Metric.closedBall 0 1 := by
    ext z
    rw [Metric.mem_closedBall, dist_zero_right]
    rfl
  have ho : IsOpen (O : Set (Extension a)) := by
    rw [hO]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hc : IsCompact (O : Set (Extension a)) := by
    rw [hO]
    exact isCompact_closedBall _ _
  have emb := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr Y.subtype_injective)
  have hlo : IsOpen (L : Set Y) := ho.matrix.preimage emb.continuous
  have hlc : IsCompact (L : Set Y) := emb.isCompact_preimage hc.matrix
  obtain ⟨hm, heq⟩ := matrixMixedChart (groupOf (conjugation a) n) (lieSpace a n)
    (fun _ _ => rfl) e h₀ he
  exact matrixHowe G Y (fun _ _ => rfl) e hm heq hb μ ψ hs hn dY t π hπ Q ht hir hQ
    (matrixShell G Y (fun _ _ => rfl) e h₀ h₁ he L hlo hlc (unitaryNilContraction F a n))

end UnitaryRegular
end Langlands.Endoscopy
