import Langlands.Endoscopy.Weighted.LeviQuotientLift

/-! # Lifting sufficiently close quotient points to regular vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo Filter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {D : BasedDatum} {K : Type*} [Field K] {S : Set D.I}

/-- Depth in the quotient sufficient for depth `n` on the covering torus. -/
def leviJetOrder (S : Set D.I) (n : ℕ) :=
  Nat.card (leviWeyl D S) * (Nat.card (leviWeyl D S) * n)

theorem le_leviJetOrder (S : Set D.I) (n : ℕ) : n ≤ leviJetOrder S n :=
  (Nat.le_mul_of_pos_left n (Nat.card_pos (α := leviWeyl D S))).trans
    (Nat.le_mul_of_pos_left _ Nat.card_pos)

/-- The ambient roots are distinguished at depth `n`, and the Levi discriminant
is distinguished from zero at the corresponding quotient depth. -/
structure LeviJetDepth (S : Set D.I) (v : AddValuation K (WithTop ℝ))
    (X : ToralPoint D K) (n : ℕ) : Prop where
  roots : RootJetDepth v X n
  product : v (ToralPoint.leviProduct S X) < ((leviJetOrder S n : ℝ) : WithTop ℝ)

theorem LeviJetDepth.eventually (S : Set D.I) (v : AddValuation K (WithTop ℝ))
    {X : ToralPoint D K} (h : ToralRegular X) : ∀ᶠ n in atTop, LeviJetDepth S v X n := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    (v.ne_top_iff.mpr (ToralPoint.leviProduct_ne_zero (S := S) h))
  obtain ⟨n, hn⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop n, RootJetDepth.eventually v h] with m hm hm'
  refine ⟨hm', ?_⟩
  rw [← hr, WithTop.coe_lt_coe]
  exact hn.trans_le (Nat.cast_le.mpr (hm.trans (le_leviJetOrder S m)))

namespace LeviQuotientChart
variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  (C : LeviQuotientChart D S P) {k : Type*} [Field k] [Algebra k K]
  {v : AddValuation K (WithTop ℝ)} {X : ToralPoint D K} {n : ℕ}
  {a : toralInvariants k P →ₐ[k] K}

theorem discriminant_ne_zero [Finite ι] (hd : LeviJetDepth S v X n)
    (h : JetValues v (leviJetOrder S n : ℝ) (C.point k X) a) :
    a (rootDiscriminant k P) ≠ 0 := by
  intro ha
  have he := h (rootDiscriminant k P)
  rw [ha, sub_zero, point_discriminant] at he
  exact hd.product.not_ge he

variable [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]
  [Module.Free ℤ V] [Module.Finite ℤ V] [P.IsReduced] [IsSepClosed K]
  [Finite k] {b : P.Base}

theorem existsUnique_nearby (hk : GoodCharacteristic k b)
    (hw : IsUnit (Nat.card D.datum.weylGroup : K))
    (hx : ∀ χ, 0 ≤ v (X χ)) (hd : LeviJetDepth S v X n)
    (h : JetValues v (leviJetOrder S n : ℝ) (C.point k X) a) :
    ∃! Y : ToralPoint D K, C.point k Y = a ∧
      ∀ χ, ((n : ℝ) : WithTop ℝ) ≤ v (Y χ - X χ) := by
  have ha := C.discriminant_ne_zero hd h
  obtain ⟨Z, hz⟩ := C.exists_vector hk ha
  have hj := (C.jet_iff k v (leviJetOrder S n) X Z).mpr (by rwa [hz])
  have hz' : ∀ χ, 0 ≤ v (Z χ) := by
    rw [← toralValue_integral_iff (k := k) (S := S)]
    exact (InvariantJet.integral_iff hj (by simp)).mp
      ((toralValue_integral_iff (k := k) (S := S)).mpr hx)
  obtain ⟨w, hnear⟩ := LeviInvariantJet.exists_weylPoint (n := n) hj hx hz' hw
  have he : C.point k (weylPoint w.val Z) = a :=
    (C.point_eq k (toralOrbit_eq_iff.mpr ⟨w.val, w.property, rfl⟩).symm).trans hz
  refine ⟨_, ⟨he, hnear⟩, ?_⟩
  rintro Y ⟨hy, hy'⟩
  exact hd.roots.unique (RootJetDepth.weyl_orders k hw) (C.orbit_eq hk ha hy he) hy' hnear

/-- A finite list of valuation bounds implies existence and uniqueness, integrality
and ambient regularity of the nearby lift. -/
theorem existsUnique_nearby_generators (hk : GoodCharacteristic k b)
    (hw : IsUnit (Nat.card D.datum.weylGroup : K))
    (hx : ∀ χ, 0 ≤ v (X χ)) (hd : LeviJetDepth S v X n) (T : ToralGenerators k P)
    (h : ∀ i, ((leviJetOrder S n : ℝ) : WithTop ℝ) ≤
      v (C.point k X (T.equiv (MvPolynomial.X i)) - a (T.equiv (MvPolynomial.X i)))) :
    ∃! Y : ToralPoint D K, C.point k Y = a ∧
      (∀ χ, ((n : ℝ) : WithTop ℝ) ≤ v (Y χ - X χ)) ∧
      (∀ χ, 0 ≤ v (Y χ)) ∧ ToralRegular Y := by
  have hj : JetValues v (leviJetOrder S n : ℝ) (C.point k X) a :=
    (jetValues_iff_generators (by simp) T (fun i => C.integral k hx _)).mpr h
  obtain ⟨Y, ⟨hy, hj'⟩, hu⟩ := C.existsUnique_nearby hk hw hx hd hj
  refine ⟨Y, ⟨hy, hj', ?_, hd.roots.regular hj'⟩, fun Z hz => hu Z ⟨hz.1, hz.2.1⟩⟩
  intro χ
  have hn : (0 : WithTop ℝ) ≤ ((n : ℝ) : WithTop ℝ) := by simp
  simpa using v.map_le_add (hn.trans (hj' χ)) (hx χ)

end LeviQuotientChart
end Langlands.Endoscopy.Weighted
