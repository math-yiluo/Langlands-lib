import Langlands.AlgebraicGeometry.NormalizationKernel
import Langlands.AlgebraicGeometry.NormalizationDefect.Fibres

/-! # Serre's delta over a local base -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Defect

variable {A Y : Scheme.{u}} {y : Y ⟶ A}

/-- A simultaneous normalization over a local ring computes the defect of
any normalization over any geometric point by a single rank. -/
theorem serreDelta_eq_local_rank {R : Type u} [CommRing R] [IsLocalRing R]
    {b : Spec (.of R) ⟶ A} (M : NormalizationFamily y b)
    (hb : IsReducedCurveFamily (pullback.snd y b))
    {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of R))
    (ht : IsReducedCurveFamily (pullback.snd y (t ≫ b)))
    {Z : Scheme.{u}} {ξ : Z ⟶ pullback y (t ≫ b)} (hξ : IsCurveNormalization ξ) :
    serreDelta (pullback.snd y (t ≫ b)) ξ = Module.finrank R (Sections (pullback.snd y b) M.ξ) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = t := ⟨Spec.preimage t, Spec.map_preimage t⟩
  let := φ.hom.toAlgebra
  let N : EquivariantNormalizationFamily (1 : Unit →* Aut (Over.mk y)) b :=
    ⟨M, 1, fun _ => show 𝟙 _ ≫ M.toFamily = M.toFamily ≫ 𝟙 _ by simp⟩
  obtain ⟨hfin, hfree⟩ := finite_free _ _ hb M.normalization
  obtain ⟨e, _⟩ := sections_equiv _ _ hb M.normalization K φ
  obtain ⟨i, hi⟩ := compare_normalization N K (Spec.map φ) hb ht hξ
  let l := linear hi (pullbackLeftPullbackSndIso_inv_snd_snd y b (Spec.map φ))
  let E := e ≪≫ₗ LinearEquiv.ofBijective l (bijective_pull hi)
  exact E.finrank_eq.symm.trans (Module.finrank_baseChange ..)

end Langlands.AlgebraicGeometry
