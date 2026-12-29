import Langlands.Endoscopy.Real.ProductRealRotationStablePacket

/-! # Outer invariance of each regular elliptic character at a stable parameter -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
attribute [local instance] RotationDatum.galoisAction

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k}

namespace Chamber

theorem markedAlternant_toggle (hn : s.NO = 2 * (m + 1)) {i : Index s} (hi : C.weight i = 0)
    (a : Move s) (f : RotationSigns z → ℂ) (r : RotationSigns z) (t : Coordinates s) :
    C.markedAlternant hn (toggle i a) f r t = C.markedAlternant hn a f r t := by
  let e : ParityMoves a ≃ ParityMoves (toggle i a) :=
    (Function.Involutive.toPerm _ (toggle_twice i)).subtypeEquiv fun b => by
      change flips a = flips b ↔ flips (toggle i a) = flips (toggle i b)
      rw [flips_toggle,flips_toggle,neg_inj]
  symm
  apply Fintype.sum_equiv e
  intro b
  have hi' : C.ordered i = 0 := by simp [ordered,hi]
  rw [← C.exponent_values,← C.exponent_values]
  have he : (e b).val = toggle i b.val := rfl
  rw [he,exponent_toggle hi']
  rfl

theorem markedQuotient_of_zero (hn : s.NO = 2 * (m + 1)) {i : Index s} (hi : C.weight i = 0)
    (a : Move s) (f : RotationSigns z → ℂ) (r : RotationSigns z) (t : Coordinates s)
    (p : Move s) (q : ℂ) :
    q * C.markedAlternant hn a f (reorderSigns hn p r) (act p t) / denominator (act p t) =
      q * C.markedAlternant hn a f r t / denominator t := by
  rcases flips_sign p with hp|hp
  · exact C.markedQuotient_act hn a f r t p hp q
  have hact : C.markedAlternant hn a f (reorderSigns hn p r) (act p t) =
      ((p.1.sign : ℤ) : ℂ) * C.markedAlternant hn (toggle i a) f r t := by
    let e : ParityMoves a ≃ ParityMoves (toggle i a) := (moveSubstitution p).subtypeEquiv fun b => by
      change flips a = flips b ↔ flips (toggle i a) = flips (moveSubstitution p b)
      rw [flips_toggle,flips_moveSubstitution,hp,neg_one_mul,neg_inj]
    rw [markedAlternant,markedAlternant,Finset.mul_sum]
    apply Fintype.sum_equiv e
    intro b
    change _ = ((p.1.sign : ℤ) : ℂ) * (f (reorderSigns hn (moveSubstitution p b.val) r) *
      (((p.1 * b.val.1).sign : ℤ) : ℂ) * ∏ j, (act (moveSubstitution p b.val) t j : ℂ) ^ C.weight j)
    rw [reorderSigns_moveSubstitution,act_moveSubstitution,Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]
    rcases Int.units_eq_one_or p.1.sign with h|h <;> simp [h]
  have hev : s.NO % 2 = 0 := by omega
  rw [hact,markedAlternant_toggle hn hi,denominator_act,orientation,hev,pow_zero,one_mul,mul_left_comm]
  exact mul_div_mul_left _ _ (by exact_mod_cast p.1.sign.ne_zero)

end Chamber

namespace Frame
universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hφ : φ.Stable)
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
local notation "H" => R.cartanSubgroup 𝔥

/-- The action takes each Cartan point to a signed permutation with unchanged plane signs.
No condition on the number of inversions is imposed. -/
def PreservesMarking (F : Frame R 𝔥 P s) (hn : s.NO = 2 * (m + 1)) (z : PairSigns m)
    (σ : G → G) : Prop :=
  ∀ t : R.cartanSubgroup 𝔥, ∃ (y : R.cartanSubgroup 𝔥) (p : Move s),
    σ (t.val : G) = (y.val : G) ∧ F.values y = act p (F.values t) ∧ planeSigns hn p z = z

include C hP hind h hx hφ M E in
theorem weightedCharacter_stable (f : F.OrientedClasses.{u,v,w} μ φ → ℂ) (t y : H)
    (hr : R.IsRegular (t.val : G)) (p : Move s) (hy : F.values y = act p (F.values t))
    (hp : planeSigns hn p z = z) : weightedCharacter f y.val = weightedCharacter f t.val := by
  let b : Move s := (1,fun _ => false)
  have ha : OrientedSpectrum φ (C.exponent b) :=
    (OrientedSpectrum.iff_signed h hx hφ).mpr (C.ordered_spectrum hx)
  let W := spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
  have hf : (f ∘ W.symm) ∘ W = f := funext fun X => congrArg f (W.symm_apply_apply X)
  have hr' : R.IsRegular (y.val : G) := by
    rw [F.regular_iff_denominator hc ht hP,hy,denominator_act]
    exact mul_ne_zero (orientation_ne p) (F.denominator_values_ne hc ht hP t hr)
  have h0 := (Chamber.stable_iff_last_zero h hx C hn).mp hφ
  have he : reorderSigns hn p (⟨z,rfl⟩ : RotationSigns z) = ⟨z,rfl⟩ := Subtype.ext hp
  rw [← hf,weightedCharacter_eq_markedAlternant hc ht hP hind h hx ha M E _ y hr',
    weightedCharacter_eq_markedAlternant hc ht hP hind h hx ha M E _ t hr,hy]
  simpa only [he] using Chamber.markedQuotient_of_zero hn h0 b (f ∘ W.symm) ⟨z,rfl⟩
    (F.values t) p (identityComponentCartanNumeratorSign P P hc)

include C hP hind h hx hφ M E in
theorem classCharacter_stable (X : F.OrientedClasses.{u,v,w} μ φ) (t y : H)
    (hr : R.IsRegular (t.val : G)) (p : Move s) (hy : F.values y = act p (F.values t))
    (hp : planeSigns hn p z = z) : classCharacter X y.val = classCharacter X t.val := by
  let f : F.OrientedClasses.{u,v,w} μ φ → ℂ := fun Z => if Z = X then 1 else 0
  have hf (l : R.zeroGroup) : weightedCharacter f l = classCharacter X l := by
    rw [weightedCharacter,finsum_eq_single _ X (fun Z hZ => by simp [f,hZ])]
    simp [f]
  rw [← hf,← hf]
  exact weightedCharacter_stable (C := C) hc ht hP hind h hx hφ M E f t y hr p hy hp

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
