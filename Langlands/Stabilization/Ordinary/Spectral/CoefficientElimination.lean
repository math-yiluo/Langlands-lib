import Langlands.Stabilization.Ordinary.Spectral.CoefficientInversion
import Langlands.Stabilization.Ordinary.Spectral.LevelElimination

/-! # Discrete coefficient comparison from restricted level hypotheses -/

noncomputable section

set_option maxHeartbeats 1800000

open scoped Classical NNReal
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters.Characters

open DiscreteCoverage

universe w u v z y r k
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  {P : Parameters.{w,u,v} A} (C : Characters.{w,u,v,k} P) (R : P.Radii)

/-- Level hypotheses for quasisplit groups, including separation on the
chosen family of geometric levels for each label. -/
structure Covers (B : ∀ i, A.Auxiliary i) : Prop where
  auxiliary : Radii.AuxiliaryCovers.{w,u,v,z} R B
  stable : ∀ i hq t, 0 ≤ t → ∀ ν, ∃ L : OrbitalLevels.{w,y} (A.site i),
    (C.basis i hq t ν).Separates L ∧ ∀ j,
      Radii.StableCover.{w,u,v,r} R hq t (L.model j)

/-- For a nonquasisplit source it suffices to have the difference cover
on refinements above a single finite set. -/
def DifferenceAbove (i : ι) (t : ℝ) (W : Finset (Place F)) : Prop :=
  ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ M, Refines (A.site i).level M → W ⊆ M.V →
      Radii.DifferenceCover.{w,u,v,r} R (i := i) t M

variable {C R} {B : ∀ i, A.Auxiliary i} {i : ι} {t : ℝ} {W : Finset (Place F)}

namespace Covers

variable (h : Covers.{w,u,v,z,y,r,k} C R B) (hc : C.Compatible) (ht : 0 ≤ t)
  (hd : DifferenceAbove R i t W)

include h in
theorem compared : Compared.{w,u,v,y,k} C R := by
  intro j hq s hs μ
  obtain ⟨L, hL, hv⟩ := h.stable j hq s hs μ
  exact ⟨L, hL, fun k => (hv k).vanishes (h.auxiliary.step.nullThrough _)⟩

include h hc ht in
theorem principal (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (ν : P.Ω i) (b : (C.basis i hq t ν).Index → ℂ) :
    C.PrincipalEquations hq b ↔ b = (C.basis i hq t ν).coeff :=
  (h.compared.induction hc i t ht ν).1.principal_iff hc hq b

include h hc ht in
theorem supported (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (ν : P.Ω i) :
    (C.basis i hq t ν).Supported :=
  ((h.compared.induction hc i t ht ν).2 hq).2

include h hc ht in
theorem stable_sum (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (x : (A.site i).Test) :
    HasSum (fun ν => ∑' φ : (C.basis i hq t ν).stable,
      (C.basis i hq t ν).coeff φ.val * (C.basis i hq t ν).chars.eval x φ.val)
      (A.stable i hq t x) := by
  refine (P.hasSum_residualSlice i id t x).congr_fun fun ν => ?_
  obtain ⟨hf, hs⟩ := (h.compared.induction hc i t ht ν).2 hq
  exact ((C.basis i hq t ν).stable_expansion hf hs x).tsum_eq

include h ht hd in
theorem difference (M : (A.site i).data.Level) (rM : Refines (A.site i).level M)
    (hM : W ⊆ M.V) (f : M.Tests) (ν : P.Ω i) : P.differenceSliceAt i t M f ν = 0 := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [differenceSliceAt, P.endoscopicSlice_quasi i hq, sub_self]
  by_cases hν : R.height i ν = t
  · exact (hd hq M rM hM).zero (h.auxiliary.step.nullThrough _) f ν hν
  have hz := R.residual_zero i t ht ν hν
  rw [P.residualSlice_eq, sub_eq_zero] at hz
  rw [differenceSliceAt, endoscopicSlice, ite_eq_right hq, add_zero, hz, sub_self]

include h ht hd in
theorem distribution : A.endoscopic i t = (A.site i).ordinary t := by
  apply (A.endoscopic_eq_iff_above i t W).mpr
  exact fun M rM hM f => R.difference_eq_zero i t ht M f
    (fun ν _ => h.difference ht hd M rM hM f ν)

include h hc ht hd in
theorem cancellation (ν : P.Ω i) (ρ : (C.rep i t ν).Index) :
    C.assembled ρ = (C.rep i t ν).ordinary ρ :=
  ((h.compared.induction hc i t ht ν).1.assembled_eq_iff hc W).mpr
    (fun M rM hM f => h.difference ht hd M rM hM f ν) ρ

include h hc ht hd in
theorem assembled_sum (x : (A.site i).Test) :
    HasSum (fun ν => ∑' ρ : (C.rep i t ν).Index,
      C.assembled ρ * (C.rep i t ν).chars.eval x ρ) ((A.site i).ordinary t x) := by
  rw [← h.distribution ht hd]
  exact (P.hasSum_endoscopicSlice i id t x).congr_fun fun ν =>
    ((h.compared.induction hc i t ht ν).1.assembled_expansion hc x).tsum_eq

end Covers

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters.Characters
