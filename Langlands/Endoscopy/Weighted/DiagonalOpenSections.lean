import Langlands.Endoscopy.Weighted.DiagonalOrbitAvoidance
import Langlands.Endoscopy.Weighted.DiagonalAuxiliaryPoint

/-! # Three local prescriptions and open conditions on all other marked branches -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates MvPolynomial Filter

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} {P : DiagonalPencil k K n} {s : Bool} {N : ℕ}
    {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ι U V}
    [Module.Free ℤ U] [Module.Finite ℤ U] {T : ToralGenerators k D}
    {δ : rootsOfUnity n K →* D.Aut}

local notation "I" => Fin (Module.finrank ℤ U)

/-- A prescribed vector lies in the principal open for every deck translate. -/
def InOpen (T : ToralGenerators k D) (δ : rootsOfUnity n K →* D.Aut)
    (f : MvPolynomial (Fin (Module.finrank ℤ U)) k) (v : Fin (Module.finrank ℤ U) → K) : Prop :=
  ∀ ξ, aeval v (action T δ ξ f) ≠ 0

variable {f : MvPolynomial (Fin (Module.finrank ℤ U)) k}

theorem JetData.inOpen_orbit {y : I → P.Jets s N} (hy : P.JetData s N T δ y)
    (h : LinearAction T δ) (o : P.FibrePoint s) (j : Fin N) {v : I → K}
    (he : ∀ i, y i j o = v i) (hv : InOpen T δ f v) :
    ∀ r ∈ o.orbit, aeval (fun i => y i j r) f ≠ 0 := by
  rintro _ ⟨g, rfl⟩
  rw [hy.move, show (fun i => y i j o) = v from funext he, aeval_carry h,
    map_ne_zero_iff _ g.1.injective]
  exact hv g.2

/-- A prescription at a point of the open preserves avoidance on the entire fibre. -/
theorem Fits.replace_open {y : I → P.Jets s N} {o : P.FibrePoint s} {v : Fin N → I → K}
    (hv : Fits T δ o v) (h : LinearAction T δ) (hy : P.JetData s N T δ y) (j : Fin N)
    (he : ∀ r, aeval (fun i => y i j r) f ≠ 0) (hu : InOpen T δ f (v j)) :
    ∃ z, P.JetData s N T δ z ∧ (∀ i l, z i l o = v l i) ∧
      (∀ r ∉ o.orbit, ∀ i l, z i l r = y i l r) ∧
      ∀ r, aeval (fun i => z i j r) f ≠ 0 := by
  obtain ⟨z, hz, ez, eo⟩ := hv.replace h hy
  refine ⟨z, hz, ez, eo, fun r => ?_⟩
  by_cases hr : r ∈ o.orbit
  · exact hz.inOpen_orbit h o j (fun i => ez i j) hu r hr
  · rw [show (fun i => z i j r) = (fun i => y i j r) from funext fun i => eo r hr i j]
    exact he r

variable (P) [NeZero n]

/-- Equivariant sections with a prescribed jet at the twisted branch, prescribed
values at the split and auxiliary branches, and open conditions off the twisted orbit. -/
structure OpenSections (T : ToralGenerators k D) (δ : rootsOfUnity n K →* D.Aut)
    (m : ℕ) (f : MvPolynomial (Fin (Module.finrank ℤ U)) k)
    (v : Fin (N+1) → Fin (Module.finrank ℤ U) → K) (w u : Fin (Module.finrank ℤ U) → K)
    (x : Fin (Module.finrank ℤ U) → P.Pair) : Prop where
  compatible : Compatible T δ P.onPair x
  section_mem (i) : x i ∈ P.sections (m * T.degree i)
  twisted (j : Fin (N+1)) (i) : (P.markedPoint true).atOrder j.val (x i).1 = v j i
  split (i) : (P.markedPoint false).val (x i).2.val = w i
  auxiliary_value (i) : P.auxiliary.val (x i).2.val = u i
  open_true (r : P.FibrePoint true) (hr : r ∉ (P.markedPoint true).orbit) :
    aeval (fun i => r.val (x i).1.val) f ≠ 0
  open_false (r : P.FibrePoint false) : aeval (fun i => r.val (x i).2.val) f ≠ 0

private theorem jet_zero_val {J : Type*} (s : Bool)
    (x : J → P.rationalPatch s) (y : J → P.Jets s (N+1))
    (he : ∀ i, P.jet s (N+1) (x i) = y i) (r : P.FibrePoint s) :
    (fun i => r.val (x i).val) = fun i => y i 0 r := by
  funext i
  rw [← he, jet_apply, Fin.val_zero, FibrePoint.atOrder_zero]

/-- The twisting bound is uniform in the polynomial and all three prescriptions. -/
theorem eventually_openSections (N : ℕ) (h : LinearAction T δ) (hn : 1 < n)
    (hd : 2 < Module.finrank k K) :
    ∀ᶠ m : ℕ in atTop, ∀ (f : MvPolynomial I k), f ≠ 0 → n * f.totalDegree < Nat.card k →
      ∀ (v : Fin (N+1) → I → K) (w u : I → K), TwistedJet T δ (P.multiplier true) v →
      TwistedJet T δ 1 (fun _ : Fin 1 => w) → InOpen T δ f w → InOpen T δ f u →
      ∃ x, P.OpenSections T δ m f v w u x := by
  filter_upwards [P.eventually_jetSections (N+1) 1 h] with m hm f hf hq v w u hv hw ew eu
  obtain ⟨a, ha, ea⟩ := P.exists_avoiding_jets true h hf hq (0 : Fin (N+1))
  obtain ⟨b, hb, eb⟩ := P.exists_avoiding_jets false h hf hq (0 : Fin 1)
  obtain ⟨y, hy, ey, yo⟩ := ((P.fits_markedPoint_iff true h).mpr hv).replace h ha
  obtain ⟨c, hc, ec, _, co⟩ := ((P.fits_markedPoint_iff false h).mpr hw).replace_open h hb 0 eb ew
  have hu : Fits T δ P.auxiliary (fun _ : Fin 1 => u) := (P.auxiliary_free hn hd).fits
  obtain ⟨z, hz, ez, zo, ezf⟩ := hu.replace_open h hc 0 co eu
  obtain ⟨x, hx, ex⟩ := hm y z hy hz
  have ht := P.jet_zero_val true (fun i => (x i).1) y (fun i => (ex i).2.1)
  have hs := P.jet_zero_val false (fun i => (x i).2) z (fun i => (ex i).2.2)
  refine ⟨x, hx, fun i => (ex i).1, fun j i => ?_, fun i => ?_, fun i => ?_,
    fun r hr => ?_, fun r => ?_⟩
  · exact (congrFun (congrFun (ex i).2.1 j) _).trans (ey i j)
  · exact (congrFun (hs _) i).trans ((zo _ (P.marked_notMem_auxiliary hn hd) i 0).trans (ec i 0))
  · exact (congrFun (hs _) i).trans (ez i 0)
  · rw [ht, show (fun i => y i 0 r) = (fun i => a i 0 r) from funext fun i => yo r hr i 0]
    exact ea r
  · rw [hs]
    exact ezf r

end Langlands.Endoscopy.Weighted.DiagonalPencil
