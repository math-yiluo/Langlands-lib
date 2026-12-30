import Langlands.Stabilization.Geometric.Descent.ParameterEmbedding

/-! # Continuous and matrix cocycles in the centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.ProfiniteCohomology
open Langlands.GaloisCohomology NumberField IsDedekindDomain
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Elliptic Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  (hG : IsConnectedReductive G) (a : Choice F G) (M : DualModel F G L)
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "A" => dualCentreRep hG

/-- Evaluation of a cocycle in the matrix centre of the L-group. -/
def asMatrix (z : cocycles A 1) (σ : Γ) : ComplexGL L.n :=
  centreMatrix hG a M (val A z σ)

theorem asMatrix_isCocycle (z : cocycles A 1) : IsCocycle L (asMatrix hG a M z) := by
  have hl : IsLocallyConstant (val A z) :=
    (isLocallyConstant_cochainOf (cocycleι A 1 z)).comp_continuous
      (continuous_pi fun _ => continuous_id)
  refine ⟨(hl.comp (centreMatrix hG a M)).continuous, fun _ => centreMatrix_mem hG a M _, ?_⟩
  rintro ⟨x, σ⟩ hx τ
  change asMatrix hG a M z (σ * τ) = asMatrix hG a M z σ * (x * asMatrix hG a M z τ * x⁻¹)
  unfold asMatrix
  rw [val_mul, centreMatrix_add, centreMatrix_galois hG a M hx]

/-- Recover the crossed homomorphism from a locally constant matrix cocycle. -/
theorem exists_asMatrix (c : Γ → ComplexGL L.n) (hl : IsLocallyConstant c) (hc : IsCocycle L c) :
    ∃ z : cocycles A 1, asMatrix hG a M z = c := by
  let v := Function.invFun (centreMatrix hG a M)
  have hv (σ : Γ) : centreMatrix hG a M (v (c σ)) = c σ :=
    Function.invFun_eq ((centreMatrix_range hG a M _).mpr (hc.2.1 σ))
  have hm (σ τ : Γ) : v (c (σ * τ)) = v (c σ) + (dualCentreRep hG).ρ σ (v (c τ)) := by
    obtain ⟨g, hg, _⟩ := (M.isDual a).2.2.2.2.2 σ
    apply centreMatrix_injective hG a M
    rw [centreMatrix_add, ← centreMatrix_galois hG a M hg, hv, hv, hv]
    exact hc.2.2 (g, σ) hg τ
  refine ⟨toCocycle A _ (hl.comp v) hm, funext fun σ => ?_⟩
  unfold asMatrix
  rw [val_toCocycle]
  exact hv σ

/-- The matrix coboundary equation on a decomposition group is equivalent
 to vanishing of the restriction of the cohomology class. -/
theorem local_iff (z : cocycles A 1) {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* Γ) :
    IsLocallyTrivialAt L (asMatrix hG a M z) (φ : H →* Γ) ↔
      (ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : H →* Γ) A)) 1).hom (cohomologyπ A 1 z) = 0 := by
  rw [map_cohomologyπ_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨b, rfl⟩ := (centreMatrix_range hG a M _).mpr hx
    refine ⟨b, fun τ => ?_⟩
    obtain ⟨g, hg, _⟩ := (M.isDual a).2.2.2.2.2 (φ τ)
    rw [eq_sub_iff_add_eq, add_comm]
    apply centreMatrix_injective hG a M
    rw [centreMatrix_add, ← centreMatrix_galois hG a M hg]
    exact (mul_inv_cancel_right (centreMatrix hG a M b * asMatrix hG a M z (φ τ)) g).symm.trans
      (congrArg (fun y => y * g⁻¹) (h τ g hg))
  · rintro ⟨b, hb⟩
    refine ⟨_, centreMatrix_mem hG a M b, fun τ g hg => ?_⟩
    apply mul_right_cancel (b := g⁻¹)
    change centreMatrix hG a M b * centreMatrix hG a M (val A z (φ τ)) * g * g⁻¹ =
      g * centreMatrix hG a M b * g⁻¹
    rw [mul_inv_cancel_right, centreMatrix_galois hG a M hg, ← centreMatrix_add, hb]
    exact congrArg (centreMatrix hG a M) (by abel)

theorem asMatrix_local (z : cocycles A 1) : z ∈ localKernel A ↔
    (∀ v : HeightOneSpectrum (𝓞 F), IsLocallyTrivialAt L (asMatrix hG a M z)
      (decompositionMonoidHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v))) ∧
    (∀ w : {w : InfinitePlace F // w.IsReal}, IsLocallyTrivialAt L (asMatrix hG a M z)
      (decompositionMonoidHom w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1))) := by
  change cohomologyπ A 1 z ∈ absoluteSha (PlaceEmbeddings.standard F) A 1 ↔ _
  rw [mem_absoluteSha]
  constructor
  · rintro ⟨hf, hr⟩
    constructor
    · intro v
      exact (local_iff hG a M z (decompositionHom (v.adicCompletion F)
        ((PlaceEmbeddings.standard F).finite v))).mpr (hf v)
    · intro w
      exact (local_iff hG a M z (decompositionHom w.1.Completion
        ((PlaceEmbeddings.standard F).infinite w.1))).mpr (hr w.1 w.2)
  · rintro ⟨hf, hr⟩
    constructor
    · intro v
      exact (local_iff hG a M z (decompositionHom (v.adicCompletion F)
        ((PlaceEmbeddings.standard F).finite v))).mp (hf v)
    · intro w hw
      exact (local_iff hG a M z (decompositionHom w.Completion
        ((PlaceEmbeddings.standard F).infinite w))).mp (hr ⟨w, hw⟩)

end Langlands.Stabilization.Geometric.Descent.Parameter
