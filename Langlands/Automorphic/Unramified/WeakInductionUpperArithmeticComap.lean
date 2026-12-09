import Langlands.Automorphic.Unramified.CuspidalSpectralArithmeticComapProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof
import Langlands.Automorphic.Unramified.WeakTransfer
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof

/-! # Weak induction under arithmetic pullback of the upper field -/

noncomputable section

set_option autoImplicit false

universe uF uE uL uV uW

open NumberField
open scoped NumberField

namespace Langlands.Global.AdelicFunctoriality

variable {F : Type uF} {E : Type uE} {L : Type uL}
  [Field F] [Field E] [NumberField E] [Field L] [NumberField L]
  [Algebra F E] [Algebra F L]

/-- An isomorphism of extensions over the same base bijects the places over each
fixed base place. -/
def finitePlacesAboveCongr (e : E ≃ₐ[F] L) (v : FinitePlace F) :
    FinitePlacesAbove E v ≃ FinitePlacesAbove L v where
  toFun w := ⟨finitePlaceEquiv e.symm.toRingEquiv w.1, by
    let := w.2
    exact HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e.symm v w.1⟩
  invFun q := ⟨finitePlaceEquiv e.toRingEquiv q.1, by
    let := q.2
    exact HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e v q.1⟩
  left_inv w := by
    apply Subtype.ext
    change finitePlaceEquiv e.toRingEquiv (finitePlaceEquiv e.symm.toRingEquiv w.1) = w.1
    rw [AlgEquiv.symm_toRingEquiv, finitePlaceEquiv_symm, Equiv.apply_symm_apply]
  right_inv q := by
    apply Subtype.ext
    change finitePlaceEquiv e.symm.toRingEquiv (finitePlaceEquiv e.toRingEquiv q.1) = q.1
    rw [AlgEquiv.symm_toRingEquiv, finitePlaceEquiv_symm, Equiv.symm_apply_apply]

@[simp] theorem finitePlacesAboveCongr_apply_val (e : E ≃ₐ[F] L) (v : FinitePlace F)
    (w : FinitePlacesAbove E v) :
    (finitePlacesAboveCongr e v w).1 = (finitePlaceEquiv e.toRingEquiv).symm w.1 := by
  change finitePlaceEquiv e.symm.toRingEquiv w.1 = (finitePlaceEquiv e.toRingEquiv).symm w.1
  rw [AlgEquiv.symm_toRingEquiv, finitePlaceEquiv_symm]

end Langlands.Global.AdelicFunctoriality

namespace Langlands.Unramified.SpectralSystem

open Langlands.Global.AdelicFunctoriality

variable {F : Type uF} {E : Type uE} {L : Type uL}
  [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
  [Algebra F E] [Algebra F L]

/-- Reindexing the upper spectrum through an isomorphism of extensions preserves
its weak induction to the fixed base spectrum. -/
theorem IsArithmeticWeakInductionOf.reindex_upper {n m : ℕ}
    {s : SpectralSystem (Langlands.Global.FinitePlace F) n}
    {t : SpectralSystem (Langlands.Global.FinitePlace L) m}
    (h : s.IsArithmeticWeakInductionOf t) (e : E ≃ₐ[F] L) :
    s.IsArithmeticWeakInductionOf (t.reindex (finitePlaceEquiv e.toRingEquiv)) := by
  classical
  refine ⟨h.1.trans (congrArg (m * ·) e.toLinearEquiv.finrank_eq.symm), ?_⟩
  filter_upwards [h.2] with v hv
  obtain ⟨hs, ht, hram, heuler⟩ := hv
  let g := finitePlacesAboveCongr e v
  have hcomm (x : F) : e.symm.toRingEquiv (algebraMap F L x) =
      algebraMap F E ((RingEquiv.refl F) x) := e.symm.commutes x
  have hRam (w : FinitePlacesAbove E v) :
      (g w).1.asIdeal.ramificationIdx (𝓞 F) = w.1.asIdeal.ramificationIdx (𝓞 F) := by
    let := w.2
    exact ramificationIdx_finitePlaceEquiv_of_comm (RingEquiv.refl F) e.symm.toRingEquiv
      hcomm v w.1
  have hDeg (w : FinitePlacesAbove E v) :
      (g w).1.asIdeal.inertiaDeg (𝓞 F) = w.1.asIdeal.inertiaDeg (𝓞 F) := by
    let := w.2
    exact inertiaDeg_finitePlaceEquiv_of_comm (RingEquiv.refl F) e.symm.toRingEquiv hcomm v w.1
  have ht' (w : FinitePlacesAbove E v) :
      w.1 ∉ (t.reindex (finitePlaceEquiv e.toRingEquiv)).exceptional := by
    simpa only [reindex, Finset.mem_map_equiv, finitePlacesAboveCongr_apply_val, g] using ht (g w)
  refine ⟨hs, ht', fun w => (hRam w).symm.trans (hram (g w)), heuler.trans ?_⟩
  unfold inducedEulerPolynomial
  symm
  apply Fintype.prod_equiv g
  intro w
  rw [reindex_eulerPolynomial, ← hDeg w]
  simp only [g, finitePlacesAboveCongr_apply_val]

end Langlands.Unramified.SpectralSystem

namespace Langlands.Automorphic.Unramified

open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.Global Langlands.Unramified

/-- Weak induction to a fixed base is preserved by arithmetic pullback of the
upper cuspidal class through an isomorphism over the base field. -/
def WeakInductionUpperArithmeticComapStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) (L : Type uL)
    [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F E] [Algebra F L] [CompactSpace (AdeleQuotient F)]
    [CompactSpace (AdeleQuotient E)] [CompactSpace (AdeleQuotient L)]
    (e : E ≃ₐ[F] L) {r m : ℕ} (c : IsoClass F r) (d : IsoClass L m),
    c.IsWeakInductionOf.{uF, uL, uV, uW} d →
    c.IsWeakInductionOf.{uF, uE, uV, uW} (d.arithmeticComap e.toRingEquiv)

/-- The arithmetic pullback preserves weak induction, witnessed by the original
lower spectrum and the reindexed upper spectrum. -/
theorem weakInductionUpperArithmeticComap :
    WeakInductionUpperArithmeticComapStatement.{uF, uE, uL, uV, uW} := by
  intro F E L _ _ _ _ _ _ _ _ _ _ _ e r m c d h
  obtain ⟨s, t, hs, ht, hst⟩ := h
  exact ⟨s, _, hs, cuspidalSpectralArithmeticComap E L e.toRingEquiv m d t ht,
    hst.reindex_upper e⟩

end Langlands.Automorphic.Unramified
