import Langlands.Endoscopy.Generic.TensorTransfer
import Langlands.Endoscopy.Generic.TensorFiberProof
import Langlands.Endoscopy.Generic.TensorSlicesProof
import Langlands.Endoscopy.Generic.QuotientOrbitsProof
import Langlands.Endoscopy.Tempered.OrbitalTransferProof
import Langlands.Endoscopy.Tempered.WeilTransferProof
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof

/-! # Synchronizing the regular rays on a product -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter
open HarmonicAnalysis.Distribution.TensorProductProof

universe g h i j v w o p q k l d n

private theorem rayProduct {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    [LocallyCompactSpace Y] [LocallyCompactSpace Z]
    [TotallyDisconnectedSpace Y] [TotallyDisconnectedSpace Z]
    [AddCommGroup Y] [Module F Y] [IsModuleTopology F Y]
    [AddCommGroup Z] [Module F Z] [IsModuleTopology F Z]
    (D D' : Distribution Y) (P P' : Distribution Z) (s : Fˣ) (m a b : ℕ) (z w : ℂ)
    (hd : (dilationRadius s ^ a) ^ m • D.comp (scalarDilation (((s ^ 2) ^ m)⁻¹)).toLinearMap =
      z • D')
    (hp : (dilationRadius s ^ b) ^ m • P.comp (scalarDilation (((s ^ 2) ^ m)⁻¹)).toLinearMap =
      w • P') :
    (dilationRadius s ^ (a + b)) ^ m • (Distribution.tensor D P).comp
      (scalarDilation (((s ^ 2) ^ m)⁻¹)).toLinearMap = (z*w) • Distribution.tensor D' P' := by
  apply LinearMap.ext
  intro φ
  obtain ⟨k, u, v, rfl⟩ := exists_eq_sum_tensor φ
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := DFunLike.congr_fun hd (u i)
  have h' := DFunLike.congr_fun hp (v i)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, smul_eq_mul] at h h' ⊢
  let c := ((s ^ 2) ^ m)⁻¹
  have he : scalarDilation c (SchwartzBruhat.tensor (u i) (v i)) =
      SchwartzBruhat.tensor (scalarDilation c (u i)) (scalarDilation c (v i)) := rfl
  rw [he, Distribution.tensor_apply_tensor, Distribution.tensor_apply_tensor, pow_add, mul_pow,
    mul_mul_mul_comm, h, h']
  ring

set_option maxHeartbeats 2000000 in
theorem tensorTransfer : TensorTransferStatement.{g,h,i,j,v,w,o,p,q,k,l,d,n} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ H _ _ _ _ _ _ _ _ _ ν _ _
    K _ _ _ _ _ _ _ _ _ ρ _ _ _ I J J' π σ σ' adm irr O R S _ _ _ A B B' T _ _ _ _ _ _ Q Z Z'
  let := t2Space_of_finiteDimensional F B.Y
  let := t2Space_of_finiteDimensional F B'.Y
  let := locallyCompactSpace_of_finiteDimensional F B.Y
  let := locallyCompactSpace_of_finiteDimensional F B'.Y
  let := B.totallyDisconnectedSpace
  let := B'.totallyDisconnectedSpace
  let : MulAction (H × K) (B.Y × B'.Y) := T.model.act
  have hrows := fun i => tensorSlices.{h,h,j,j,p,q,l,d} ν ρ (fun _ _ => rfl) (Z i) (Z' i)
  constructor
  · choose W hw using fun i => (hrows i).1
    exact ⟨W, hw⟩
  intro W hw
  have hv := fun i => ((hrows i).2 (W i) (hw i)).1
  refine ⟨hv, ?_⟩
  intro X M b b₁ b₂ u f f' r₀ E Δ r r' q₀ s hK hΔ hvol hint hd hd₁ hd₂ hM hu hf hf'
    hs hnorm hshift hx hz hz'
  have norm : fourierTransferFactor ψ A.β T.model.β * Δ r₀ = 1 := by
    rw [hΔ]
    exact (weilTransfer.2 ψ A.β T.model.β E.qS E.q E.Q E.q' E.Q' E.e E.e'
      E.common E.extra E.εS E.εT E.εT' E.Δw E.Δs E.Δopp E.nonsingular
      E.decomp E.decomp' E.rescale E.rescale' E.related E.whittaker E.opposite).2 hK.1 hK.2
  rw [← eq_inv_of_mul_eq_one_left norm] at hint
  obtain ⟨_, _, hprod, -⟩ := tensorFiber ψ ν ρ σ σ' adm irr B B' T f f' hf hf'
  have hdim : Module.finrank F T.model.Y = T.model.D.dim + (r + r') := by
    change Module.finrank F (B.Y × B'.Y) = (B.D.dim + B'.D.dim) + (r + r')
    rw [Module.finrank_prod, hd₁, hd₂, add_add_add_comm]
  have hr : CommonRay X W A.D.dim T.model.D.dim q₀ s := by
    filter_upwards [hshift] with m hm
    obtain ⟨i, z, w, hy, h, h'⟩ := hm
    refine ⟨i, z*w, hy, ?_⟩
    unfold OrbitRow.ray
    erw [hv q₀, hv i]
    exact rayProduct _ _ _ _ s m B.D.dim B'.D.dim z w h h'
  have hsl := ((hrows q₀).2 (W q₀) (hw q₀)).2 B.D B'.D s (fun _ => 1) (fun _ => 1) hz hz'
  simp only [mul_one] at hsl
  exact ⟨norm, orbitalTransfer ψ μ (ν.prod ρ) A.symm A.nondeg A.dY T.model.symm
    T.model.nondeg T.model.dY A.D T.model.D Δ X W A.e T.model.e M (r + r') u _ q₀ s
    hvol hint hd hdim hM hu hprod hs hnorm hr hx hsl⟩

end Langlands.Endoscopy.Generic
