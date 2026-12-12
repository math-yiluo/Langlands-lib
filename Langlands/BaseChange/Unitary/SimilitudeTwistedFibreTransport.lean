import Langlands.BaseChange.Unitary.SimilitudeTwistedFibreTranslation
import Langlands.BaseChange.Unitary.SimilitudeTwistedConjugateNorm
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-!
# Transport of twisted regular similitude classes

Centralizer translation carries a complete family of representatives of a
regular norm fibre to a complete family at the translated regular parameter.
-/

open Langlands.Shimura.KottwitzLocal Langlands.TraceFormula Set

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

set_option maxHeartbeats 800000 in
/-- A conjugator of two regular norm matrices conjugates the images of every
commuting base matrix under their respective norm frames. -/
private theorem conjugates_lifts_of_conjugates_norm {γ u : D.base.G}
    (hγ : D.base.IsRegularSemisimple γ) (hu : Commute u γ)
    {δ ε s t k : D.upper.G} (a b : D.upper.H)
    (ha : MulAut.conj a (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (hb : MulAut.conj b (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm ε))
    (hs : D.upper.matrixUnit s = MulAut.conj a (D.upper.matrixUnit (D.baseChange u)))
    (ht : D.upper.matrixUnit t = MulAut.conj b (D.upper.matrixUnit (D.baseChange u)))
    (hk : k⁻¹ * D.norm δ * k = D.norm ε) : k⁻¹ * s * k = t := by
  let K := D.upper.matrixUnit k
  let X := D.upper.matrixUnit (D.baseChange γ)
  let U := D.upper.matrixUnit (D.baseChange u)
  have he : K⁻¹ * (a * X * a⁻¹) * K = b * X * b⁻¹ := by
    simpa only [map_mul, map_inv, ← ha, ← hb, MulAut.conj_apply] using
      congrArg D.upper.matrixUnit hk
  have hX : Commute (b⁻¹ * K⁻¹ * a) X := show (b⁻¹ * K⁻¹ * a) * X = _ from calc
    _ = b⁻¹ * (K⁻¹ * (a * X * a⁻¹) * K) * (K⁻¹ * a) := by group
    _ = _ := by rw [he]; group
  have hU : Commute (b⁻¹ * K⁻¹ * a) U :=
    Commute.units_of_val (D.upper.unitary.commute_of_commute_regular (D.regular_baseChange hγ)
      hX.units_val ((hu.map D.baseChange).map D.upper.matrixUnit).units_val)
  apply D.upper.matrixUnit_injective
  rw [map_mul, map_mul, map_inv, hs, ht, MulAut.conj_apply, MulAut.conj_apply]
  change K⁻¹ * (a * U * a⁻¹) * K = b * U * b⁻¹
  calc
    _ = b * ((b⁻¹ * K⁻¹ * a) * U) * (a⁻¹ * K) := by group
    _ = _ := by rw [hU.eq]; group

set_option maxHeartbeats 800000 in
/-- With the frames fixed, a rational twisted conjugator works before and
after translation by a centralizer point. -/
theorem twistedConj_eq_iff_translateNormRepresentative {γ : D.base.G}
    (hγ : D.base.IsRegularSemisimple γ) (u : D.base.centralizer γ)
    (hη : D.base.IsRegularSemisimple (u.val ^ D.degree * γ))
    (δ ε : {δ : D.upper.G | D.IsNormOf γ δ})
    (a : {a : D.upper.H // MulAut.conj a (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.norm δ.val)})
    (b : {b : D.upper.H // MulAut.conj b (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.norm ε.val)}) (k : D.upper.G) :
    twistedConj D.action.toMonoidHom k δ.val = ε.val ↔
      twistedConj D.action.toMonoidHom k (D.translateNormRepresentative hγ δ a u).val =
        (D.translateNormRepresentative hγ ε b u).val := by
  let s : D.normTwistedCentralizer δ.val :=
    (D.twistedCentralizerConj hγ a.val a.property δ.property.1).toMulEquiv.toEquiv.toFun u
  let t : D.normTwistedCentralizer ε.val :=
    (D.twistedCentralizerConj hγ b.val b.property ε.property.1).toMulEquiv.toEquiv.toFun u
  change (k⁻¹ * δ.val * D.action k = ε.val) ↔
    (k⁻¹ * (s.val * δ.val) * D.action k = t.val * ε.val)
  have hu : Commute u.val γ := Subgroup.mem_centralizer_singleton_iff.mp u.property
  have hs : D.upper.matrixUnit s.val = MulAut.conj a.val (D.upper.matrixUnit (D.baseChange u.val)) := rfl
  have ht : D.upper.matrixUnit t.val = MulAut.conj b.val (D.upper.matrixUnit (D.baseChange u.val)) := rfl
  have hmul : k⁻¹ * (s.val * δ.val) * D.action k =
      (k⁻¹ * s.val * k) * (k⁻¹ * δ.val * D.action k) := by group
  constructor
  · intro h
    have hk := (D.norm_twistedConj k δ.val).symm.trans (congrArg D.norm h)
    rw [hmul, D.conjugates_lifts_of_conjugates_norm hγ hu a.val b.val a.property b.property hs ht hk, h]
  · intro h
    have hk := (D.norm_twistedConj k (s.val * δ.val)).symm.trans (congrArg D.norm h)
    have hu' : Commute u.val (u.val ^ D.degree * γ) :=
      ((Commute.refl u.val).pow_right D.degree).mul_right hu
    have hks := D.conjugates_lifts_of_conjugates_norm hη hu' a.val b.val
      (D.translateNormRepresentative_frame hγ δ a u) (D.translateNormRepresentative_frame hγ ε b u)
      hs ht hk
    rw [hmul, hks] at h
    exact mul_left_cancel h

set_option maxHeartbeats 1000000 in
/-- Keeping the norm frames and translating by a centralizer point transports
all rational twisted classes and preserves their indices. -/
def transportTwistedRepresentatives {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (u : D.base.centralizer γ) (hη : D.base.IsRegularSemisimple (u.val ^ D.degree * γ))
    (r : ConjugacyRepresentatives D.action.toMonoidHom {δ | D.IsNormOf γ δ})
    (a : ∀ i, {a : D.upper.H // MulAut.conj a (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.norm (r.rep i).val)}) :
    ConjugacyRepresentatives D.action.toMonoidHom {δ | D.IsNormOf (u.val ^ D.degree * γ) δ} where
  count := r.count
  rep i := D.translateNormRepresentative hγ (r.rep i) (a i) u
  covers z := by
    let η := u.val ^ D.degree * γ
    have hu : Commute u.val γ := Subgroup.mem_centralizer_singleton_iff.mp u.property
    have huη : Commute u.val η := ((Commute.refl u.val).pow_right D.degree).mul_right hu
    let v : D.base.centralizer η := ⟨u.val⁻¹, Subgroup.mem_centralizer_singleton_iff.mpr huη.inv_left⟩
    have hv : v.val ^ D.degree * (u.val ^ D.degree * γ) = γ := by
      simp [v, inv_pow, ← mul_assoc]
    let b : {b : D.upper.H // MulAut.conj b (D.upper.matrixUnit (D.baseChange η)) =
        D.upper.matrixUnit (D.norm z.val)} := ⟨z.property.2.choose, z.property.2.choose_spec⟩
    let x₀ := D.translateNormRepresentative hη z b v
    let x : {x : D.upper.G | D.IsNormOf γ x} := ⟨x₀.val, by simpa only [hv] using x₀.property⟩
    let t : D.normTwistedCentralizer z.val :=
      (D.twistedCentralizerConj hη b.val b.property z.property.1).toMulEquiv.toEquiv.toFun v
    let c : {c : D.upper.H // MulAut.conj c (D.upper.matrixUnit (D.baseChange γ)) =
        D.upper.matrixUnit (D.norm x.val)} := ⟨b.val, by
      change MulAut.conj b.val (D.upper.matrixUnit (D.baseChange γ)) =
        D.upper.matrixUnit (D.norm (t.val * z.val))
      have hframe := D.translateNormRepresentative_frame hη z b v
      rw [hv] at hframe
      exact hframe⟩
    let s : D.normTwistedCentralizer x.val :=
      (D.twistedCentralizerConj hγ c.val c.property x.property.1).toMulEquiv.toEquiv.toFun u
    have hs : s.val = t.val⁻¹ := by
      apply D.upper.matrixUnit_injective
      rw [map_inv]
      change MulAut.conj b.val (D.upper.matrixUnit (D.baseChange u.val)) =
        (MulAut.conj b.val (D.upper.matrixUnit (D.baseChange u.val⁻¹)))⁻¹
      simp only [map_inv, inv_inv]
    have hx : (D.translateNormRepresentative hγ x c u).val = z.val := by
      change s.val * (t.val * z.val) = z.val
      rw [hs, inv_mul_cancel_left]
    obtain ⟨i, k, hk, h⟩ := r.covers x
    refine ⟨i, k, hk, ?_⟩
    rw [← hx]
    exact (D.twistedConj_eq_iff_translateNormRepresentative hγ u hη (r.rep i) x (a i) c k).mp h
  distinct i j := by
    rintro ⟨k, hk, h⟩
    exact r.distinct i j ⟨k, hk,
      (D.twistedConj_eq_iff_translateNormRepresentative hγ u hη (r.rep i) (r.rep j) (a i) (a j) k).mpr h⟩

end

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
