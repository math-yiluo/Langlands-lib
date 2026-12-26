import Langlands.Endoscopy.Weighted.AdjacentCentralizer
import Langlands.Endoscopy.Weighted.SignedReflectionPoint

/-! # Inversion products of the centralizer at an adjacent pair -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal WeylCup

variable {G I K U V P : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]
  [CommGroup P] {C : TorusComplex G U V} {a : G →* MulAut K} (s : RootSigns G I)
  (h : G) (i : I) (hn : ∀ j, s.neg h j = true ↔ j = i) (hb : s.back h i = i)

namespace RootSigns
include hn hb

theorem back_central {g : G} (hg : g * h = h * g) : s.back g i = i := by
  have e := s.mul g h i
  rw [hg,s.mul] at e
  change xor (s.neg h i) (s.neg g (s.back h i)) = xor (s.neg g i) (s.neg h (s.back g i)) at e
  rw [hb,(hn i).mpr rfl] at e
  apply (hn _).mp
  cases he : s.neg g i <;> simpa [he] using e.symm

theorem neg_central {g : G} (hg : g * h = h * g) (j : I) :
    s.neg g (s.back h j) = s.neg g j := by
  have e := s.mul g h j
  rw [hg,s.mul] at e
  change xor (s.neg h j) (s.neg g (s.back h j)) = xor (s.neg g j) (s.neg h (s.back g j)) at e
  have he : s.neg h (s.back g j) = s.neg h j := by
    apply Bool.eq_iff_iff.mpr
    rw [hn,hn,← (s.back g).injective.eq_iff (a := j) (b := i),s.back_central h i hn hb hg]
  rw [he,Bool.xor_comm (s.neg g j)] at e
  exact Bool.xor_right_inj.mp e

/-- Each element of the centralizer preserves the direction, with one
of the two signs. Multiplication by the reflection toggles that sign. -/
def orientationAt (hn : ∀ j, s.neg h j = true ↔ j = i) (hb : s.back h i = i) : Adjacent.Orientation h where
  positive g := s.neg g i = false
  cases g hg := by
    by_cases he : s.neg g i = false
    · exact Or.inl he
    · right
      rw [hg,s.mul]
      change xor (s.neg h i) (s.neg g (s.back h i)) = false
      rw [hb,(hn i).mpr rfl]
      simp [he]
end RootSigns

namespace WeylCup.Adjacent
variable {s h i} [Fintype I] (R : Adjacent U P) (r : s.Coordinates a C)
  (ha : ∀ t, a h t = t) (hα : ∀ u, R.α (C.act₀ h u) = (R.β u)⁻¹)
  (hfold : ∀ j t, R.α (r.coroot j t) = R.β (r.coroot j t))
  (v : V) (f : I → K → K) (hv : ∀ j, r.root j (C.act₁ h v) = r.root j v)
  (he : ∀ j z, f (s.back h j) z = f j z)

/-- Insert trivial coroots at directions absent from the inversion set.
The surviving factors are paired by the reflection on the indices. -/
def centralFactors (hn : ∀ j, s.neg h j = true ↔ j = i) (hb : s.back h i = i)
    (g : G) (hg : g * h = h * g) (hi : s.neg g i = false)
    (ha : ∀ t, a h t = t) (hα : ∀ u, R.α (C.act₀ h u) = (R.β u)⁻¹)
    (hfold : ∀ j t, R.α (r.coroot j t) = R.β (r.coroot j t))
    (hv : ∀ j, r.root j (C.act₁ h v) = r.root j v)
    (he : ∀ j z, f (s.back h j) z = f j z) : R.Inversions K I where
  reflect := s.back h
  coroot j := if s.neg g j then r.coroot j else 1
  parameter j := if s.neg g j then f j (r.root j v) else 1
  permute j := by
    rw [s.neg_central h i hn hb hg]
    split
    · rename_i hj
      have hne : s.neg h j ≠ true := by
        intro e
        rw [(hn j).mp e,hi] at hj
        contradiction
      have e := (r.root_eq h j v).symm.trans (hv j)
      rw [ite_eq_right hne,ha] at e
      rw [e,he]
    · rfl
  folded j t := by split <;> simp [hfold]
  reflect_root j t := by
    rw [s.neg_central h i hn hb hg]
    split
    · rename_i hj
      have hne : s.neg h j ≠ true := by
        intro e
        rw [(hn j).mp e,hi] at hj
        contradiction
      have e := hα (r.coroot (s.back h j) t)
      rw [r.coroot_eq,ite_eq_right hne,ha,hfold] at e
      rw [hfold,← inv_inj,inv_inv,← e]
    · simp

include ha hα hfold hv he in
theorem inversion_mem (hn : ∀ j, s.neg h j = true ↔ j = i) (hb : s.back h i = i)
    (g : G) (hg : g * h = h * g) (hi : s.neg g i = false) (hs : ∀ t : K, ∃ u, u ^ 2 = t) :
    r.inversion g (fun j => f j (r.root j v)) ∈ R.kernel := by
  have e := (R.centralFactors r v f hn hb g hg hi ha hα hfold hv he).product_mem hs
  have eq : r.inversion g (fun j => f j (r.root j v)) =
      (R.centralFactors r v f hn hb g hg hi ha hα hfold hv he).product := by
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [centralFactors]
    split <;> simp
  exact eq.symm ▸ e

variable {J Z : Type*} [Group J] [MulAction J Z] {j : U →* J} (w : R.PinnedVector j Z)

include ha hα hfold hv he in
theorem corrected_slice (hn : ∀ j, s.neg h j = true ↔ j = i) (hb : s.back h i = i)
    (hs : ∀ t : K, ∃ u, u ^ 2 = t) (y : G → U) (u : U)
    (hx : r.common.full.IsCycle (r.correctedFill v f y * r.common.full.boundary (u,1)))
    (hr : (r.correctedFill v f y * r.common.full.boundary (u,1)).1 h = 1)
    (hw : ∀ g, g * h = h * g → s.neg g i = false →
      j (y g * (u⁻¹ * C.act₀ g u)) • w.family 1 = w.family 1) (g : G) (hg : g * h = h * g) :
    (r.correctedFill v f y * r.common.full.boundary (u,1)).1 g ∈
      R.slice (MulEquiv.refl (I → K)) i := by
  apply centralizer (s.orientationAt h i hn hb) hx hr _ g hg
  intro k hkh hi
  change s.neg k i = false at hi
  rw [mem_slice]
  constructor
  · change r.inversion k (fun j => f j (r.root j v)) * y k *
      (u⁻¹ * (C.act₀ k u * r.left k 1)) ∈ R.kernel
    rw [map_one,mul_one,mul_assoc]
    exact R.kernel.mul_mem (R.inversion_mem r ha hα hfold v f hv he hn hb k hkh hi hs)
      (w.in_kernel (hw k hkh hi))
  · change (r.right k v * ((1 : I → K)⁻¹ * s.act a k 1)) i = 1
    rw [map_one,inv_one,mul_one,mul_one]
    simp [RootSigns.Coordinates.right,hi]

end WeylCup.Adjacent

namespace WeylCup.SignedAction.Words
variable {Λ Γ : Type} [Group Λ] [Group Γ] [Fintype I] {J Z : Type*} [Group J]
  [MulDistribMulAction Λ J] [MulAction J Z]
  {X : TorusComplex Λ U V} {δ : Λ →* MulAut K} {s₀ : RootSigns Λ I}
  {L : SignedAction Γ s₀} {r : s₀.Coordinates δ X} {j : U →* J} {n m : Λ → J}
  {g : J} {v : V} {A B : I → K} (w : L.Words r j n m g v A B)
  (b : I → Bool) (p : s₀.Restriction n) (q : s₀.Restriction m)
  (hp : p.Labels j (fun i => r.coroot i (A i)))
  (hq : q.Labels ((MulAut.conj g⁻¹).toMonoidHom.comp j) (fun i => r.coroot i (B i)))
  {l : p.H} {k : q.H} (hl : p.Chamber b l) (hk : q.Chamber b k)
include w hp hq hl hk

/-- In the new chamber a boundary in the original torus changes the
conjugator on the left without modifying either section. -/
theorem ratio_shift (u : U) (d : Λ) :
    j (r.wordChange b (A / B) d * w.y d * (u⁻¹ * X.act₀ d u)) =
      normalizerRatio d (p.inChamber l d) (q.inChamber k d) (j u * g) := by
  symm
  refine normalizerRatio_boundary _ _ _ _ _ _ _ _ (w.ratio_change b p q hp hq hl hk d).symm ?_
  rw [p.inChamber_eq b hp hl,mul_inv_rev,mul_assoc,mul_assoc,← mul_assoc (d • j u),
    ← mul_assoc (n d),← mul_assoc (n d) (d • j u),← w.act,← map_inv,← map_mul,← map_mul]
  simp [mul_comm]

/-- In particular the shifted torus ratio fixes any vector to which
both words carry the same source vector. -/
theorem ratio_fixes (u : U) (d : Λ) (z z' : Z)
    (hz : p.inChamber l d • z = z')
    (hz' : (j u * g * q.inChamber k d * (d • (j u * g))⁻¹) • z = z') :
    j (r.wordChange b (A / B) d * w.y d * (u⁻¹ * X.act₀ d u)) • z' = z' := by
  rw [w.ratio_shift b p q hp hq hl hk,normalizerRatio]
  have he : p.inChamber l d * d • (j u * g) * (q.inChamber k d)⁻¹ * (j u * g)⁻¹ =
      p.inChamber l d * (j u * g * q.inChamber k d * (d • (j u * g))⁻¹)⁻¹ := by group
  rw [he,mul_smul,← hz',inv_smul_smul,hz,hz']

end WeylCup.SignedAction.Words
end Langlands.Endoscopy.Weighted
