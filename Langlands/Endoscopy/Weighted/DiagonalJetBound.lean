import Langlands.Endoscopy.Weighted.DiagonalProjector
import Langlands.Endoscopy.Weighted.DiagonalOpenSections

/-! # A uniform twisting bound for simultaneous jets -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates PowerSeries

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) [NeZero n] (s r : Bool) (N M : ℕ)

/-- Lift the first `N` coefficients on one fibre with control of the degree. -/
theorem bounded_jet (v : P.Jets s N) (hv : ∀ j, FibrePoint.Rational (v j)) :
    ∃ (x : P.rationalPatch s) (y : P.rationalPatch r),
      P.Piece s r (Module.finrank k K * (n - 1) + N) x.val y.val ∧ P.jet s N x = v := by
  induction N with
  | zero => exact ⟨0, 0, Piece.zero, funext fun j => j.elim0⟩
  | succ N ih =>
    obtain ⟨x, y, h, hx⟩ := ih (fun j => v j.castSucc) fun j => hv _
    have hr : FibrePoint.Rational (v (Fin.last N) - P.jet s (N+1) x (Fin.last N)) := by
      intro o
      simp only [Pi.sub_apply, hv _ o, rational_jet P s _ x _ o, map_sub]
    obtain ⟨a, b, hab, ha⟩ := hr.bounded_interpolate r
    have hp := ((Piece.first (P := P) (s := s) (r := r)).pow N).mul hab
    rw [one_mul, one_pow, one_mul, Nat.add_comm] at hp
    refine ⟨x + P.parameter s ^ N * a, y * P.parameter r ^ 1 + b * P.parameter r ^ 1, ?_, ?_⟩
    · simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, parameter_val,
        ← Nat.add_assoc]
      exact (h.pad 1).add (hp.pad 1)
    funext j o
    rw [jet_apply, map_add, FibrePoint.atOrder_apply _ _ (_ * _), map_mul, map_pow,
      FibrePoint.series_parameter, coeff_X_pow_mul']
    by_cases hj : N ≤ j.val
    · have he : j = Fin.last N := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) hj)
      subst j
      simp only [Fin.val_last, le_refl, ite_true, Nat.sub_self, coeff_zero_eq_constantCoeff,
        FibrePoint.constantCoeff_series, ha, Pi.sub_apply, jet_apply, add_sub_cancel]
    · rw [ite_eq_right hj, add_zero]
      exact congrFun (congrFun hx ⟨j.val, Nat.lt_of_not_ge hj⟩) o

/-- Increase the degree so the opposite jet vanishes. -/
theorem bounded_jet_zero {m : ℕ} (hm : Module.finrank k K * (n - 1) + N + M ≤ m)
    (v : P.Jets s N) (hv : ∀ j, FibrePoint.Rational (v j)) :
    ∃ (x : P.rationalPatch s) (y : P.rationalPatch r),
      P.Piece s r m x.val y.val ∧ P.jet s N x = v ∧ P.jet r M y = 0 := by
  obtain ⟨x, y, h, hx⟩ := P.bounded_jet s r N v hv
  let d := Module.finrank k K * (n - 1) + N
  have hd : d + M ≤ m := hm
  have hp := h.pad (m - d)
  rw [Nat.add_sub_of_le (show d ≤ m by omega)] at hp
  exact ⟨x, y * P.parameter r ^ (m-d), hp, hx,
    P.jet_zero_of_dvd r M (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)⟩

/-- Graph of simultaneous jet evaluation restricted to homogeneous expressions. -/
def boundedJetGraph (m : ℕ) : Submodule k (P.Pair × (P.Jets true N × P.Jets false M)) where
  carrier := {z | z.1 ∈ P.boundedSections m ∧ P.jetPair N M z.1 = z.2}
  zero_mem' := ⟨(P.boundedSections m).zero_mem, map_zero _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(P.boundedSections m).add_mem hx.1 hy.1,
      (map_add _ _ _).trans (congrArg₂ (· + ·) hx.2 hy.2)⟩
  smul_mem' := by
    intro c x hx
    exact ⟨(P.boundedSections m).smul_mem c hx.1, (map_smul _ c _).trans (congrArg (c • ·) hx.2)⟩

theorem bounded_jetPair {m : ℕ} (hm : Module.finrank k K * (n - 1) + N + M ≤ m)
    (v : P.Jets true N) (w : P.Jets false M)
    (hv : ∀ j, FibrePoint.Rational (v j)) (hw : ∀ j, FibrePoint.Rational (w j)) :
    ∃ x, (x, (v, w)) ∈ P.boundedJetGraph N M m := by
  obtain ⟨a, b, hab, ha, hb⟩ := P.bounded_jet_zero true false N M hm v hv
  obtain ⟨c, d, hcd, hc, hd⟩ := P.bounded_jet_zero false true M N (m := m) (by omega) w hw
  refine ⟨(a + d, b + c), hab.add hcd.symm, Prod.ext ?_ ?_⟩
  · change P.jet true N (a + d) = v
    rw [map_add, ha, hd, add_zero]
  · change P.jet false M (b + c) = w
    rw [map_add, hb, hc, zero_add]

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ι U V}
    [Module.Free ℤ U] [Module.Finite ℤ U] {T : ToralGenerators k D}
    {δ : rootsOfUnity n K →* D.Aut} {m : ℕ}

local notation "I" => Fin (Module.finrank ℤ U)

/-- Preserve all prescribed jets of an equivariant tuple in any sufficiently large twist. -/
theorem bounded_replacement (h : LinearAction T δ)
    (hm : Module.finrank k K * (n - 1) + N + M ≤ m)
    {x : I → P.Pair} (hx : Compatible T δ P.onPair x) :
    ∃ z, Compatible T δ P.onPair z ∧ ∀ i, z i ∈ P.boundedSections (m * T.degree i) ∧
      P.jetPair N M (z i) = P.jetPair N M (x i) := by
  have hy : Compatible T δ (P.onJetPair N M) (fun i => P.jetPair N M (x i)) := by
    intro ξ i
    rw [← P.jetPair_deck, hx, map_sum]
    simp only [map_smul]
  refine hy.interpolate h P.deck_card_unit (fun d => P.boundedJetGraph N M (m*d)) ?_ ?_
  · intro d ξ a b ha
    exact ⟨P.onPair_bounded ξ ha.1, (P.jetPair_deck N M ξ a).trans (congrArg _ ha.2)⟩
  · intro i
    exact P.bounded_jetPair N M (hm.trans (Nat.le_mul_of_pos_right m (T.positive i))) _ _
      (P.rational_jet true N (x i).1) (P.rational_jet false M (x i).2)

variable {P N} {f : MvPolynomial (Fin (Module.finrank ℤ U)) k}
    {v : Fin (N+1) → Fin (Module.finrank ℤ U) → K} {w u : Fin (Module.finrank ℤ U) → K}
    {x z : Fin (Module.finrank ℤ U) → P.Pair} {l : ℕ}

/-- The conditions away from the twisted orbit use only the constant coefficients. -/
theorem OpenSections.of_jetPair (hx : P.OpenSections T δ l f v w u x)
    (hz : Compatible T δ P.onPair z)
    (hm : ∀ i, z i ∈ P.sections (m * T.degree i))
    (he : ∀ i, P.jetPair (N+1) 1 (z i) = P.jetPair (N+1) 1 (x i)) :
    P.OpenSections T δ m f v w u z := by
  have ht (i : I) (j : Fin (N+1)) (o : P.FibrePoint true) :
      o.atOrder j.val (z i).1 = o.atOrder j.val (x i).1 :=
    congrFun (congrFun (congrArg Prod.fst (he i)) j) o
  have hs (i : I) (o : P.FibrePoint false) : o.val (z i).2.val = o.val (x i).2.val := by
    rw [← FibrePoint.atOrder_zero, ← FibrePoint.atOrder_zero]
    exact congrFun (congrFun (congrArg Prod.snd (he i)) 0) o
  refine ⟨hz, hm, fun j i => (ht i j _).trans (hx.twisted j i),
    fun i => (hs i _).trans (hx.split i), fun i => (hs i _).trans (hx.auxiliary_value i), ?_, ?_⟩
  · intro o ho
    have hh (i : I) : o.val (z i).1.val = o.val (x i).1.val := by
      simpa using ht i 0 o
    simp_rw [hh]
    exact hx.open_true o ho
  · intro o
    simp_rw [hs]
    exact hx.open_false o

theorem OpenSections.bounded (hx : P.OpenSections T δ l f v w u x) (h : LinearAction T δ)
    (hm : Module.finrank k K * (n - 1) + (N+1) + 1 ≤ m) :
    ∃ z, P.OpenSections T δ m f v w u z ∧ ∀ i, z i ∈ P.boundedSections (m * T.degree i) := by
  obtain ⟨z, hz, he⟩ := P.bounded_replacement (N+1) 1 h hm hx.compatible
  exact ⟨z, hx.of_jetPair hz (fun i => P.boundedSections_le _ (he i).1) (fun i => (he i).2),
    fun i => (he i).1⟩

end Langlands.Endoscopy.Weighted.DiagonalPencil
