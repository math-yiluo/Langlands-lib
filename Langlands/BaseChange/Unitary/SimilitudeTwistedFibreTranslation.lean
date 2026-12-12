import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.PowerRoots

/-!
# Translation of regular similitude norm representatives

Rational twisted centralizers lift a multiplier of the base parameter by a
centralizer power. The same ambient frame then aligns the translated norm.
-/

open Langlands.TraceFormula Set

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- Multiplication by a twisted stabilizer element multiplies the norm by its
power of degree equal to that of the cyclic action. -/
theorem norm_mul_of_mem_twistedCentralizer {δ t : D.upper.G}
    (ht : t ∈ D.normTwistedCentralizer δ) : D.norm (t * δ) = t ^ D.degree * D.norm δ := by
  let σ := MulAut.conj δ * D.action
  have hσ : σ t = t := by
    change δ * D.action t * δ⁻¹ = t
    calc
      _ = t * (t⁻¹ * δ * D.action t) * δ⁻¹ := by group
      _ = _ := by rw [show t⁻¹ * δ * D.action t = δ from ht]; group
  have hn (k : ℕ) : orderedNorm σ k t = t ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [orderedNorm_succ', ih, map_pow, hσ, pow_succ']
  exact (orderedNorm_mul D.action D.degree t δ).trans (congrArg (· * D.norm δ) (hn D.degree))

theorem regular_norm_of_isNormOf {γ : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (hδ : D.IsNormOf γ δ) :
    D.upper.IsRegularSemisimple (D.norm δ) := by
  obtain ⟨-, h, hh⟩ := hδ
  change D.upper.unitary.IsRegularSemisimple (D.upper.matrixUnit (D.norm δ))
  rw [← hh]
  exact D.upper.unitary.isRegularSemisimple_conj (D.regular_baseChange hγ) h

@[simp] theorem twistedCentralizerConj_multiplier {γ : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (h : D.upper.H)
    (hh : MulAut.conj h (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (hν : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ)) (x : D.base.centralizer γ) :
    D.upper.multiplier (D.twistedCentralizerConj hγ h hh hν x).val = D.upper.multiplier (D.baseChange x.val) :=
  rfl

/-- The norm frame of a translated representative is the original frame. -/
theorem translateNormRepresentative_frame {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (δ : {δ : D.upper.G | D.IsNormOf γ δ})
    (a : {a : D.upper.H // MulAut.conj a (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.norm δ.val)}) (t : D.base.centralizer γ) :
    MulAut.conj a.val (D.upper.matrixUnit (D.baseChange (t.val ^ D.degree * γ))) =
      D.upper.matrixUnit (D.norm
        (((D.twistedCentralizerConj hγ a.val a.property δ.property.1).toMulEquiv.toEquiv.toFun t).val *
          δ.val)) := by
  let s : D.normTwistedCentralizer δ.val :=
    (D.twistedCentralizerConj hγ a.val a.property δ.property.1).toMulEquiv.toEquiv.toFun t
  change _ = D.upper.matrixUnit (D.norm (s.val * δ.val))
  rw [D.norm_mul_of_mem_twistedCentralizer s.property]
  simp only [map_mul, map_pow, a.property]
  rfl

set_option maxHeartbeats 800000 in
/-- Multiply an upper representative by the image of a base centralizer
point. Its norm represents the base parameter multiplied by the corresponding
power of the point. -/
def translateNormRepresentative {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (δ : {δ : D.upper.G | D.IsNormOf γ δ})
    (a : {a : D.upper.H // MulAut.conj a (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.norm δ.val)}) (t : D.base.centralizer γ) :
    {δ' : D.upper.G | D.IsNormOf (t.val ^ D.degree * γ) δ'} := by
  let s : D.normTwistedCentralizer δ.val :=
    (D.twistedCentralizerConj hγ a.val a.property δ.property.1).toMulEquiv.toEquiv.toFun t
  refine ⟨s.val * δ.val, ?_, a.val, D.translateNormRepresentative_frame hγ δ a t⟩
  let : Nontrivial D.extension.L := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    have hr : Module.finrank F D.extension.L = 0 := Module.finrank_zero_of_subsingleton
    exact D.cyclic.pos.ne' (D.cyclic.2.1.symm.trans hr)
  apply Units.map_injective (f := (algebraMap F D.extension.L).toMonoidHom)
    (algebraMap F D.extension.L).injective
  rw [← D.norm_multiplier, D.norm_mul_of_mem_twistedCentralizer s.property]
  let f := Units.map (algebraMap F D.extension.L).toMonoidHom
  change f (D.base.multiplier (t.val ^ D.degree * γ)) =
    D.upper.multiplier (s.val ^ D.degree * D.norm δ.val)
  have hν : D.scalarNorm (D.upper.multiplier δ.val) = D.base.multiplier γ :=
    δ.property.1.symm
  rw [D.base.multiplier.map_mul, D.base.multiplier.map_pow, f.map_mul, f.map_pow,
    D.upper.multiplier.map_mul, D.upper.multiplier.map_pow, D.norm_multiplier, hν]
  rfl

end

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
