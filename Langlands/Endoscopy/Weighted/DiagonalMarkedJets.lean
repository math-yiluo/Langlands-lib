import Langlands.Endoscopy.Weighted.DiagonalOrbitJets

/-! # Frobenius constraints at the two chosen branches -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates Langlands.Galois.FiniteField Filter

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] {P : DiagonalPencil k K n} {s : Bool} {N M : ℕ}

local notation "G" => Gal(K/k) × rootsOfUnity n K

namespace FibrePoint
variable (o : P.FibrePoint s)

/-- Projection onto the Galois group is injective on a stabilizer. -/
theorem stabilizer_ext {g b : G} (hg : o.move g = o) (hb : o.move b = o)
    (he : g.1 = b.1) : g = b := by
  refine Prod.ext he ((o.conjugate b.1).translate_injective ?_)
  rw [move, he] at hg
  exact hg.trans hb.symm

/-- A stabilizer element lying over Frobenius generates the entire stabilizer. -/
theorem stabilizer_generated {g : G} (hg : o.move g = o) (he : g.1 = arithmetic k K)
    (b : G) (hb : o.move b = o) : ∃ d : ℕ, g ^ d = b := by
  obtain ⟨i, hi⟩ := arithmetic_generates k K b.1
  have hp (d : ℕ) : o.move (g ^ d) = o := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ, move_mul, hg, ih]
  exact ⟨i.val, o.stabilizer_ext (hp _) hb (by change g.1 ^ i.val = b.1; rw [he, hi])⟩

/-- No nonidentity combination of Galois and deck actions fixes the point. -/
def Free : Prop := ∀ g : Gal(K/k) × rootsOfUnity n K, o.move g = o → g = 1

end FibrePoint

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] {T : ToralGenerators k D}
  {δ : rootsOfUnity n K →* D.Aut}

local notation "I" => Fin (Module.finrank ℤ U)

/-- The Frobenius relation with specified deck multiplier. -/
def TwistedJet (T : ToralGenerators k D) (δ : rootsOfUnity n K →* D.Aut)
    (ξ : rootsOfUnity n K) (v : Fin N → Fin (Module.finrank ℤ U) → K) : Prop :=
  ∀ j i, arithmetic k K (v j i) = ∑ l, matrix T δ ξ i l • v j l

variable {o : P.FibrePoint s} {v : Fin N → Fin (Module.finrank ℤ U) → K}

omit [NeZero n] in
theorem FibrePoint.Free.fits (ho : o.Free) : Fits T δ o v := by
  intro g hg j
  rw [ho g hg, carry_one]

theorem fits_iff_twistedJet (h : LinearAction T δ) {ξ : rootsOfUnity n K}
    (ho : o.conjugate (arithmetic k K) = o.translate ξ) :
    Fits T δ o v ↔ TwistedJet T δ ξ v := by
  have he : o.move (arithmetic k K, 1) = o.move (1, ξ) := by simp [FibrePoint.move, ho]
  constructor
  · intro hv j i
    simpa using congrFun (hv.congr h he j) i
  · intro hv b hb j
    let g : G := ((1, ξ) : G)⁻¹ * (arithmetic k K, 1)
    have hg : o.move g = o := by
      dsimp only [g]
      rw [FibrePoint.move_mul, he, ← FibrePoint.move_mul,
        inv_mul_cancel, FibrePoint.move_one]
    have ht : carry T δ (arithmetic k K, 1) (v j) = carry T δ (1, ξ) (v j) := by
      funext i
      simpa using hv j i
    have hf : carry T δ g (v j) = v j := by
      dsimp only [g]
      rw [carry_mul h, ht, ← carry_mul h, inv_mul_cancel, carry_one]
    obtain ⟨d, rfl⟩ := o.stabilizer_generated hg (by simp [g]) b hb
    clear hb
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ, carry_mul h, hf, ih]

variable (P s)

theorem fits_markedPoint_iff (h : LinearAction T δ) :
    Fits T δ (P.markedPoint s) v ↔ TwistedJet T δ (P.multiplier s) v :=
  fits_iff_twistedJet h (P.conjugate_markedPoint s)

omit [NeZero n] in
theorem twistedJet_one (w : Fin N → I → k) :
    TwistedJet T δ 1 (fun j i => algebraMap k K (w j i)) := by
  intro j i
  simp [matrix_one, Matrix.one_apply, ite_smul]

variable (N M)

/-- Interpolate at both chosen branches, with the freedom to impose arbitrary jets
on another orbit with trivial stabilizer in the split fibre. -/
theorem eventually_threeJets (h : LinearAction T δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : P.FibrePoint false), a.Free → P.markedPoint false ∉ a.orbit →
      ∀ (v : Fin N → I → K) (w u : Fin M → I → K),
      TwistedJet T δ (P.multiplier true) v → TwistedJet T δ 1 w →
      ∃ x : I → P.Pair, Compatible T δ P.onPair x ∧ ∀ i,
        x i ∈ P.sections (m * T.degree i) ∧
        (∀ j : Fin N, (P.markedPoint true).atOrder j.val (x i).1 = v j i) ∧
        (∀ j : Fin M, (P.markedPoint false).atOrder j.val (x i).2 = w j i) ∧
        (∀ j : Fin M, a.atOrder j.val (x i).2 = u j i) := by
  filter_upwards [P.eventually_jetSections N M h] with m hm a ha hd v w u hv hw
  obtain ⟨y, hy, ey, _⟩ := ((P.fits_markedPoint_iff true h).mpr hv).replace h jetData_zero
  obtain ⟨z, hz, ez, _⟩ := ((P.fits_markedPoint_iff false h).mpr hw).replace h jetData_zero
  obtain ⟨z', hz', ea, eo⟩ := (ha.fits (v := u)).replace h hz
  obtain ⟨x, hx, ex⟩ := hm y z' hy hz'
  refine ⟨x, hx, fun i => ⟨(ex i).1, fun j => ?_, fun j => ?_, fun j => ?_⟩⟩
  · exact (congrFun (congrFun (ex i).2.1 j) _).trans (ey i j)
  · exact (congrFun (congrFun (ex i).2.2 j) _).trans ((eo _ hd i j).trans (ez i j))
  · exact (congrFun (congrFun (ex i).2.2 j) _).trans (ea i j)

end Langlands.Endoscopy.Weighted.DiagonalPencil
