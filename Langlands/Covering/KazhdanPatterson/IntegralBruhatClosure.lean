import Langlands.Covering.KazhdanPatterson.LiftedIwahori
import Langlands.Covering.KazhdanPatterson.IntegralMonomialKernel
import Langlands.Group.RankOneBruhatCovering

/-! # The Iwahori–Bruhat closure of a lifted Iwahori-type subgroup -/

noncomputable section

namespace Langlands.Group.RankOneBruhat

variable {G : Type*} [Group G] {U M : Subgroup G}

/-- A variant of the rank-one step: each point of `A` is either carried into `U` by `r`, or
factors through `B` and `M`. -/
theorem mul_mem_doubleCosets_of_rankOne_or {r g : G} (hr : r ∈ M) (A B V : Set G)
    (hfactor : ∀ u ∈ U, ∃ q ∈ V, ∃ a ∈ A, u = q * a)
    (hV : ∀ q ∈ V, r * q * r⁻¹ ∈ U)
    (hB : ∀ b ∈ B, r * b * r⁻¹ ∈ U)
    (hrank : ∀ a ∈ A, r * a * r⁻¹ ∈ U ∨ ∃ x ∈ B, ∃ m ∈ M, ∃ y ∈ B, a = x * m * y)
    (hsign : ∀ n ∈ M, (∀ a ∈ A, n⁻¹ * a * n ∈ U) ∨ (∀ b ∈ B, n⁻¹ * b * n ∈ U))
    (hg : g ∈ doubleCosets U M) : r * g ∈ doubleCosets U M := by
  obtain ⟨u, hu, n, hn, v, hv, rfl⟩ := hg
  obtain ⟨q, hq, a, ha, rfl⟩ := hfactor u hu
  have hqU := hV q hq
  rcases hsign n hn with hpos | hneg
  · refine ⟨r * q * r⁻¹, hqU, r * n, M.mul_mem hr hn,
      (n⁻¹ * a * n) * v, U.mul_mem (hpos a ha) hv, ?_⟩
    group
  · rcases hrank a ha with haU | ⟨x, hx, m, hm, y, hy, rfl⟩
    · refine ⟨(r * q * r⁻¹) * (r * a * r⁻¹), U.mul_mem hqU haU, r * n, M.mul_mem hr hn,
        v, hv, ?_⟩
      group
    · refine ⟨(r * q * r⁻¹) * (r * x * r⁻¹), U.mul_mem hqU (hB x hx),
        r * m * n, M.mul_mem (M.mul_mem hr hm) hn,
        (n⁻¹ * y * n) * v, U.mul_mem (hneg y hy) hv, ?_⟩
      group

end Langlands.Group.RankOneBruhat

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL toGL_injective transvection transvection_add)
open GeneralLinear
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_mul_mul_apply)
open Group.RankOneBruhat

section Entries

variable {n : ℕ} {F : Type*} [Field F]

/-- The entries of a matrix conjugated by a monomial matrix. -/
theorem monomialRepresentative_conj_apply (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ)
    (g : GeneralLinear n F) (a b : Fin n) :
    (monomialRepresentative w d * g * (monomialRepresentative w d)⁻¹) a b =
      (d (w⁻¹ a) : F) * g (w⁻¹ a) (w⁻¹ b) * ((d (w⁻¹ b))⁻¹ : Fˣ) := by
  rw [monomialRepresentative, mul_inv_rev, ← map_inv diagonalUnits]
  rw [show permutation n F w * diagonalUnits d * g *
      (diagonalUnits d⁻¹ * (permutation n F w)⁻¹) =
    permutation n F w * (diagonalUnits d * g * diagonalUnits d⁻¹) *
      (permutation n F w)⁻¹ from by group]
  rw [permutation_conjugate_entry, diagonalUnits_mul_mul_apply]
  rfl

/-- A permutation of `Fin n` other than the identity moves some index upwards. -/
theorem exists_lt_apply_of_ne_one {w : Equiv.Perm (Fin n)} (hw : w ≠ 1) : ∃ j, j < w j := by
  by_contra h
  simp only [not_exists, not_lt] at h
  apply hw
  have hsum : ∑ j, ((w j : Fin n) : ℕ) = ∑ j : Fin n, (j : ℕ) :=
    Equiv.sum_comp w (fun j => (j : ℕ))
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), ((w j : Fin n) : ℕ) ≤ (j : ℕ) :=
    fun j _ => Fin.le_iff_val_le_val.mp (h j)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  apply Equiv.ext
  intro j
  apply Fin.ext
  simpa using heq j (Finset.mem_univ j)

/-- The simple transposition preserves the order of every pair other than its own. -/
theorem simpleSwap_lt_simpleSwap {r : ℕ} (i : Fin r) {a b : Fin (r + 1)} (hab : a < b)
    (ht : ¬ (a = i.castSucc ∧ b = i.succ)) : simpleSwap i a < simpleSwap i b := by
  simp only [simpleSwap, Equiv.swap_apply_def]
  split_ifs with ha h'a hb h'b <;> simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ] at * <;> omega

end Entries

namespace IwahoriLevel

variable {F : Type*} [Field F] (P : IwahoriLevel F)

/-- If `1 ∉ 𝔞`, no element of `V` lies in `𝔞`. -/
theorem val_not_mem (hone : (1 : F) ∉ P.𝔞) {v : Fˣ} (hv : v ∈ P.V) : (v : F) ∉ P.𝔞 := by
  intro h
  apply hone
  have h' := P.mul_mem _ (P.integral v hv).2 _ h
  rwa [← Units.val_mul, inv_mul_cancel, Units.val_one] at h'

/-- If `1 ∉ 𝔞` and every element of `O` outside `𝔞` comes from `V`, then `-1 ∈ V`. -/
theorem neg_one_mem (hone : (1 : F) ∉ P.𝔞)
    (hloc : ∀ t ∈ P.O, t ∉ P.𝔞 → ∃ u ∈ P.V, (u : F) = t) : (-1 : Fˣ) ∈ P.V := by
  obtain ⟨u, hu, hu1⟩ := hloc (-1) (P.O.neg_mem P.O.one_mem)
    (fun h => hone (by simpa using P.𝔞.neg_mem h))
  have hu' : u = -1 := Units.ext (by rw [hu1]; simp)
  rwa [hu'] at hu

/-- Conjugation by a monomial matrix with entries in `V` and permutation `w` sends an upper
unitriangular matrix with integral entries into the integral upper unitriangular subgroup,
provided the input matrix vanishes at every position `(i, j)` with `i < j` whose order `w`
reverses (`w j < w i`). Nothing is asserted about the entries of the conjugate at such
positions. -/
theorem monomial_conj_mem_upper {m : ℕ} {g : SpecialLinearGroup (Fin m) F}
    {w : Equiv.Perm (Fin m)} {d : Fin m → Fˣ} (hg : toGL g = monomialRepresentative w d)
    (hd : ∀ j, d j ∈ P.V) {b : SpecialLinearGroup (Fin m) F} (hb : b ∈ P.upper m)
    (hzero : ∀ i j, i < j → w j < w i → b i j = 0) : g * b * g⁻¹ ∈ P.upper m := by
  have happ (x y : Fin m) : (g * b * g⁻¹ : SpecialLinearGroup (Fin m) F) x y =
      (d (w⁻¹ x) : F) * b (w⁻¹ x) (w⁻¹ y) * ((d (w⁻¹ y))⁻¹ : Fˣ) := by
    change (toGL (g * b * g⁻¹)) x y = _
    rw [map_mul, map_mul, map_inv, hg, monomialRepresentative_conj_apply]
    rfl
  have hbu := (mem_slUpperUnipotent_iff b).mp hb.1
  have hbO (x y : Fin m) : b x y ∈ P.O :=
    ((GeneralLinearGroup.mem_integralSubgroup (Fin m) P.O _).mp hb.2).1 x y
  refine mem_upperUnitriangularIn_of_entries P.O ((mem_slUpperUnipotent_iff _).mpr
    ⟨fun x y hyx => ?_, fun x => ?_⟩) fun x y _ => ?_
  · rw [happ]
    have hzero' : b (w⁻¹ x) (w⁻¹ y) = 0 := by
      rcases lt_trichotomy (w⁻¹ x) (w⁻¹ y) with hlt | heq | hgt
      · apply hzero _ _ hlt
        have h1 : w (w⁻¹ x) = x := w.apply_symm_apply x
        have h2 : w (w⁻¹ y) = y := w.apply_symm_apply y
        rw [h1, h2]
        exact hyx
      · exact absurd (w⁻¹.injective heq) hyx.ne'
      · exact hbu.1 _ _ hgt
    rw [hzero', mul_zero, zero_mul]
  · rw [happ, hbu.2, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [happ]
    exact P.O.mul_mem (P.O.mul_mem (P.integral _ (hd _)).1 (hbO _ _))
      (P.integral _ (hd _)).2

end IwahoriLevel

variable {r : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)
  (P : IwahoriLevel F) (hV : HasTrivialCorootDefectsOn e hq he hc hk P.V)
  (hD : ∀ (k : Fin r), ∀ u ∈ P.V, (u : F) - 1 ∈ P.𝔞 → ∀ b : Fˣ,
    rootCorootPowerDefect e hq he hc hk (Fin.castSucc_lt_succ (i := k)).ne u b = 1)

section Iwahori

theorem upperTransvectionPowerLift_mem_liftedIwahori {i j : Fin (r + 1)} (hij : i < j) {t : F}
    (ht : t ∈ P.O) :
    transvectionPowerLift e hq hij.ne t ∈ liftedIwahori e hq he hc hk P hV hD := by
  refine ⟨1, 1, ⟨transvection hij.ne t, transvection_mem_upperUnitriangularIn P.O hij ht⟩, ?_⟩
  rw [iwahoriUpperLift_transvection e hq he hc hk P hij ht, map_one, map_one, one_mul, one_mul]

theorem lowerTransvectionPowerLift_mem_liftedIwahori {i j : Fin (r + 1)} (hij : j < i) {t : F}
    (ht : t ∈ P.𝔞) :
    transvectionPowerLift e hq hij.ne' t ∈ liftedIwahori e hq he hc hk P hV hD := by
  refine ⟨⟨transvection hij.ne' t, transvection_mem_lowerUnitriangularIn P.le_O P.mul_mem hij ht⟩,
    1, 1, ?_⟩
  rw [iwahoriLowerLift_transvection e hq he hc hk P hij ht, map_one, map_one, mul_one, mul_one]

/-- The canonical root lifts lying in the lifted Iwahori-type subgroup: upper ones with
integral parameter and all those with parameter in `𝔞`. -/
theorem transvectionPowerLift_mem_liftedIwahori {i j : Fin (r + 1)} (hij : i ≠ j) {t : F}
    (ht : (i < j ∧ t ∈ P.O) ∨ t ∈ P.𝔞) :
    transvectionPowerLift e hq hij t ∈ liftedIwahori e hq he hc hk P hV hD := by
  rcases ht with ⟨hlt, ht⟩ | ht
  · exact upperTransvectionPowerLift_mem_liftedIwahori e hq he hc hk P hV hD hlt ht
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact upperTransvectionPowerLift_mem_liftedIwahori e hq he hc hk P hV hD hlt (P.le_O t ht)
    · exact lowerTransvectionPowerLift_mem_liftedIwahori e hq he hc hk P hV hD hgt ht

theorem integralTorus_le_liftedIwahori :
    integralTorus e hq he hc hk hV ≤ liftedIwahori e hq he hc hk P hV hD := by
  rintro _ ⟨τ, rfl⟩
  exact ⟨1, τ, 1, by rw [map_one, map_one, one_mul, mul_one]⟩

/-- Conjugating a canonical root lift by an element over a monomial matrix with entries in `V`
lands in the lifted Iwahori-type subgroup when the conjugated root is positive and the
parameter integral, or when the parameter lies in `𝔞`. -/
theorem conj_transvectionPowerLift_mem_liftedIwahori {g : W} {w : Equiv.Perm (Fin (r + 1))}
    {d : Fin (r + 1) → Fˣ} (hg : toGL (q g) = monomialRepresentative w d) (hd : ∀ j, d j ∈ P.V)
    {i j : Fin (r + 1)} (hij : i ≠ j) {t : F} (ht : (w i < w j ∧ t ∈ P.O) ∨ t ∈ P.𝔞) :
    g * transvectionPowerLift e hq hij t * g⁻¹ ∈ liftedIwahori e hq he hc hk P hV hD := by
  rw [conj_transvectionPowerLift e hq hc hk g hij (w.injective.ne hij) _
    (monomial_conj_transvection (q g) w d hg hij)]
  have hdc : ((d i / d j : Fˣ) : F) ∈ P.O := (P.integral _ (P.V.div_mem (hd i) (hd j))).1
  apply transvectionPowerLift_mem_liftedIwahori e hq he hc hk P hV hD
  rcases ht with ⟨hlt, ht⟩ | ht
  · exact Or.inl ⟨hlt, P.O.mul_mem hdc ht⟩
  · exact Or.inr (P.mul_mem _ hdc _ ht)

/-- Conjugation by an element over a monomial matrix with entries in `V` carries the lifted
lower part into the lifted Iwahori-type subgroup. -/
theorem conj_iwahoriLowerLift_mem_liftedIwahori {g : W} {w : Equiv.Perm (Fin (r + 1))}
    {d : Fin (r + 1) → Fˣ} (hg : toGL (q g) = monomialRepresentative w d) (hd : ∀ j, d j ∈ P.V)
    (a : P.lower (r + 1)) :
    g * iwahoriLowerLift e hq he hc hk P a * g⁻¹ ∈ liftedIwahori e hq he hc hk P hV hD := by
  let I := liftedIwahori e hq he hc hk P hV hD
  let S : Subgroup (SpecialLinearGroup (Fin (r + 1)) F) :=
    ((I.comap (MulAut.conj g).toMonoidHom).comap (splitLowerHom e hq he hc hk)).map
      (slLowerUnipotent (r + 1) F).subtype
  have hmem : a.val ∈ S := lowerUnitriangular_mem_of_roots P.𝔞 S.toSubmonoid
    (fun i j hij t ht => ⟨lowerRootHom hij (Multiplicative.ofAdd t), by
        change g * splitLowerHom e hq he hc hk (lowerRootHom hij (Multiplicative.ofAdd t)) *
          g⁻¹ ∈ I
        rw [splitLowerHom_lowerRootHom]
        exact conj_transvectionPowerLift_mem_liftedIwahori e hq he hc hk P hV hD hg hd
          hij.ne' (Or.inr ht), rfl⟩)
    a.val a.property.1 a.property.2.1 a.property.2.2
  obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.mp hmem
  have hax : Subgroup.inclusion (lowerUnitriangularIn_le P.le_O P.mul_mem) a = x :=
    Subtype.ext hxa.symm
  change g * splitLowerHom e hq he hc hk (Subgroup.inclusion _ a) * g⁻¹ ∈ I
  rw [hax]
  exact hx

/-- Conjugation by an element over a monomial matrix with entries in `V` carries the lift of
an upper unitriangular integral matrix into the lifted Iwahori-type subgroup, provided the
entries vanish wherever the permutation reverses the order. -/
theorem conj_iwahoriUpperLift_mem_liftedIwahori {g : W} {w : Equiv.Perm (Fin (r + 1))}
    {d : Fin (r + 1) → Fˣ} (hg : toGL (q g) = monomialRepresentative w d) (hd : ∀ j, d j ∈ P.V)
    (b : P.upper (r + 1)) (hzero : ∀ i j, i < j → w j < w i → b.val i j = 0) :
    g * iwahoriUpperLift e hq he hc hk P b * g⁻¹ ∈ liftedIwahori e hq he hc hk P hV hD := by
  let b' : P.upper (r + 1) :=
    ⟨q g * b.val * (q g)⁻¹, P.monomial_conj_mem_upper hg hd b.property hzero⟩
  have h : iwahoriUpperLift e hq he hc hk P b' * g = g * iwahoriUpperLift e hq he hc hk P b :=
    splitUpperHom_mul_eq_mul e hq he hc hk _ _ g
      (by change q g * b.val * (q g)⁻¹ * q g = q g * b.val; group)
  rw [← h, mul_inv_cancel_right]
  exact ⟨1, 1, b', by rw [map_one, map_one, one_mul, one_mul]⟩

/-- Below the diagonal, the projection of an element of the lifted Iwahori-type subgroup has
entries in `𝔞`. -/
theorem liftedIwahori_entry_mem {x : W} (hx : x ∈ liftedIwahori e hq he hc hk P hV hD)
    {i j : Fin (r + 1)} (hji : j < i) : (q x) i j ∈ P.𝔞 := by
  obtain ⟨a, τ, b, rfl⟩ := hx
  have htm : ((q (integralTorusLift e hq he hc hk hV τ) : SpecialLinearGroup (Fin (r + 1)) F) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) F) = Matrix.diagonal fun i => (torusEntries P τ i : F) :=
    congrArg Units.val (toGL_integralTorusLift_eq e hq he hc hk P hV τ)
  have hbu := (mem_slUpperUnipotent_iff b.val).mp b.property.1
  have hbO (x y : Fin (r + 1)) : b.val x y ∈ P.O :=
    ((GeneralLinearGroup.mem_integralSubgroup (Fin (r + 1)) P.O _).mp b.property.2).1 x y
  rw [map_mul, map_mul, iwahoriLowerLift_projects, iwahoriUpperLift_projects]
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  rw [htm, Matrix.mul_assoc, Matrix.mul_apply]
  apply AddSubgroup.sum_mem
  intro k _
  rw [Matrix.diagonal_mul]
  by_cases hk : k < i
  · rw [mul_comm]
    exact P.mul_mem _ (P.O.mul_mem (torusEntries_integral P τ k).1 (hbO k j)) _
      (a.property.2.2 i k hk)
  · have hb0 : b.val k j = 0 := hbu.1 k j (lt_of_lt_of_le hji (not_lt.mp hk))
    rw [hb0, mul_zero, mul_zero]
    exact P.𝔞.zero_mem

/-- If `1 ∉ 𝔞`, a monomial matrix with entries in `V` in the projection of the lifted
Iwahori-type subgroup is diagonal. -/
theorem perm_eq_one_of_mem_liftedIwahori (hone : (1 : F) ∉ P.𝔞) {x : W}
    (hx : x ∈ liftedIwahori e hq he hc hk P hV hD) {w : Equiv.Perm (Fin (r + 1))}
    {d : Fin (r + 1) → Fˣ} (hxd : toGL (q x) = monomialRepresentative w d)
    (hd : ∀ j, d j ∈ P.V) : w = 1 := by
  by_contra hw
  obtain ⟨j, hj⟩ := exists_lt_apply_of_ne_one hw
  have hmem := liftedIwahori_entry_mem e hq he hc hk P hV hD hx hj
  have hentry := congrArg (fun g : GeneralLinear (r + 1) F => g (w j) j) hxd
  simp only [monomialRepresentative_entry] at hentry
  change (q x) (w j) j = _ at hentry
  rw [hentry] at hmem
  exact P.val_not_mem hone (hd j) hmem

end Iwahori

section Closure

variable (hr : 2 ≤ r) (hone : (1 : F) ∉ P.𝔞)
  (hloc : ∀ t ∈ P.O, t ∉ P.𝔞 → ∃ u ∈ P.V, (u : F) = t)

/-- The subgroup generated by the lifted Iwahori-type subgroup and the canonical simple Weyl
lifts. -/
def iwahoriWeylClosure : Subgroup W :=
  Subgroup.closure ((liftedIwahori e hq he hc hk P hV hD : Set W) ∪
    Set.range (powerMonomialLiftData e hq he).simpleWeyl)

theorem liftedIwahori_le_iwahoriWeylClosure :
    liftedIwahori e hq he hc hk P hV hD ≤ iwahoriWeylClosure e hq he hc hk P hV hD :=
  fun _ hx => Subgroup.subset_closure (Or.inl hx)

theorem simpleWeyl_mem_iwahoriWeylClosure (k : Fin r) :
    (powerMonomialLiftData e hq he).simpleWeyl k ∈ iwahoriWeylClosure e hq he hc hk P hV hD :=
  Subgroup.subset_closure (Or.inr ⟨k, rfl⟩)

theorem integralMonomial_le_iwahoriWeylClosure (hneg : (-1 : Fˣ) ∈ P.V) :
    integralMonomial e hq he hc hk hV hneg ≤ iwahoriWeylClosure e hq he hc hk P hV hD :=
  integralMonomial_le e hq he hc hk hV hneg _
    ((integralTorus_le_liftedIwahori e hq he hc hk P hV hD).trans
      (liftedIwahori_le_iwahoriWeylClosure e hq he hc hk P hV hD))
    (simpleWeyl_mem_iwahoriWeylClosure e hq he hc hk P hV hD)

include hr hone hloc in
/-- The rank-one step: left multiplication by a simple Weyl lift preserves the union of the
double cosets of the lifted Iwahori-type subgroup through the generated monomial subgroup. -/
theorem simpleWeyl_mul_mem_doubleCosets (k : Fin r) {g : W}
    (hg : g ∈ doubleCosets (liftedIwahori e hq he hc hk P hV hD)
      (integralMonomial e hq he hc hk hV (P.neg_one_mem hone hloc))) :
    (powerMonomialLiftData e hq he).simpleWeyl k * g ∈
      doubleCosets (liftedIwahori e hq he hc hk P hV hD)
        (integralMonomial e hq he hc hk hV (P.neg_one_mem hone hloc)) := by
  have hneg := P.neg_one_mem hone hloc
  let I := liftedIwahori e hq he hc hk P hV hD
  let M := integralMonomial e hq he hc hk hV hneg
  let rk := (powerMonomialLiftData e hq he).simpleWeyl k
  let i₀ := k.castSucc
  let i₁ := k.succ
  have hlt : i₀ < i₁ := Fin.castSucc_lt_succ
  let w := simpleSwap k
  let d (j : Fin (r + 1)) : Fˣ := if j = i₁ then -1 else 1
  have hdV : ∀ j, d j ∈ P.V := fun j => by
    show (if j = i₁ then (-1 : Fˣ) else 1) ∈ P.V
    split_ifs
    · exact hneg
    · exact P.V.one_mem
  have hrd : toGL (q rk) = monomialRepresentative w d := by
    rw [(powerMonomialLiftData e hq he).simpleWeyl_projects, toGL_simpleWeylMatrix]
  have hw₀ : w i₀ = i₁ := by simp [w, i₀, i₁, simpleSwap]
  have hw₁ : w i₁ = i₀ := by simp [w, i₀, i₁, simpleSwap]
  let A : Set W := {x | ∃ t ∈ P.O, x = transvectionPowerLift e hq hlt.ne t}
  let B : Set W := {x | ∃ t ∈ P.O, x = transvectionPowerLift e hq hlt.ne' t}
  let Vs : Set W := {z | rk * z * rk⁻¹ ∈ I}
  refine mul_mem_doubleCosets_of_rankOne_or
    (simpleWeyl_mem_integralMonomial e hq he hc hk hV hneg k) A B Vs ?_ (fun _ h => h) ?_ ?_ ?_ hg
  · rintro _ ⟨a, τ, b, rfl⟩
    have hbO (x y : Fin (r + 1)) : b.val x y ∈ P.O :=
      ((GeneralLinearGroup.mem_integralSubgroup (Fin (r + 1)) P.O _).mp b.property.2).1 x y
    have hbu := (mem_slUpperUnipotent_iff b.val).mp b.property.1
    let c : F := b.val i₀ i₁
    let yc : P.upper (r + 1) :=
      ⟨transvection hlt.ne c, transvection_mem_upperUnitriangularIn P.O hlt (hbO i₀ i₁)⟩
    let yc' : P.upper (r + 1) := ⟨transvection hlt.ne (-c),
      transvection_mem_upperUnitriangularIn P.O hlt (P.O.neg_mem (hbO i₀ i₁))⟩
    let b' := b * yc'
    have hbb : b = b' * yc := by
      apply Subtype.ext
      change b.val = b.val * transvection hlt.ne (-c) * transvection hlt.ne c
      rw [mul_assoc, ← transvection_add, neg_add_cancel,
        Matrix.SpecialLinearGroup.transvection_coeff_zero, mul_one]
    have hb'0 : b'.val i₀ i₁ = 0 := by
      change ((b.val : Matrix (Fin (r + 1)) (Fin (r + 1)) F) *
        Matrix.transvection i₀ i₁ (-c)) i₀ i₁ = 0
      rw [Matrix.mul_transvection_apply_same]
      change c + -c * b.val i₀ i₀ = 0
      rw [hbu.2 i₀]
      ring
    have hyc : iwahoriUpperLift e hq he hc hk P yc = transvectionPowerLift e hq hlt.ne c :=
      iwahoriUpperLift_transvection e hq he hc hk P hlt (hbO i₀ i₁)
    refine ⟨iwahoriLowerLift e hq he hc hk P a * integralTorusLift e hq he hc hk hV τ *
      iwahoriUpperLift e hq he hc hk P b', ?_, transvectionPowerLift e hq hlt.ne c,
      ⟨c, hbO i₀ i₁, rfl⟩, ?_⟩
    · show rk * (iwahoriLowerLift e hq he hc hk P a * integralTorusLift e hq he hc hk hV τ *
        iwahoriUpperLift e hq he hc hk P b') * rk⁻¹ ∈ I
      have hsplit : rk * (iwahoriLowerLift e hq he hc hk P a *
          integralTorusLift e hq he hc hk hV τ * iwahoriUpperLift e hq he hc hk P b') * rk⁻¹ =
          (rk * iwahoriLowerLift e hq he hc hk P a * rk⁻¹) *
            (rk * integralTorusLift e hq he hc hk hV τ * rk⁻¹) *
            (rk * iwahoriUpperLift e hq he hc hk P b' * rk⁻¹) := by
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [hsplit]
      refine I.mul_mem (I.mul_mem ?_ ?_) ?_
      · exact conj_iwahoriLowerLift_mem_liftedIwahori e hq he hc hk P hV hD hrd hdV a
      · exact integralTorus_le_liftedIwahori e hq he hc hk P hV hD
          (conj_mem_integralTorus e hq he hc hk hV hr
            (simpleWeyl_mem_slMonomialOn e hq he hneg k) ⟨τ, rfl⟩)
      · apply conj_iwahoriUpperLift_mem_liftedIwahori e hq he hc hk P hV hD hrd hdV b'
        intro x y hxy hwyx
        by_cases hxy0 : x = i₀ ∧ y = i₁
        · obtain ⟨rfl, rfl⟩ := hxy0
          exact hb'0
        · exact absurd hwyx (not_lt.mpr (simpleSwap_lt_simpleSwap k hxy hxy0).le)
    · rw [hbb, map_mul, hyc]
      simp only [mul_assoc]
  · rintro _ ⟨t, ht, rfl⟩
    exact conj_transvectionPowerLift_mem_liftedIwahori e hq he hc hk P hV hD hrd hdV hlt.ne'
      (Or.inl ⟨by rw [hw₀, hw₁]; exact hlt, ht⟩)
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h𝔞 : t ∈ P.𝔞
    · exact Or.inl (conj_transvectionPowerLift_mem_liftedIwahori e hq he hc hk P hV hD hrd hdV
        hlt.ne (Or.inr h𝔞))
    · right
      obtain ⟨u, hu, hut⟩ := hloc t ht h𝔞
      let b : Fˣ := -u⁻¹
      have hbV : b ∈ P.V := by
        change -u⁻¹ ∈ P.V
        rw [← neg_one_mul]
        exact P.V.mul_mem hneg (P.V.inv_mem hu)
      have hbO : (b : F) ∈ P.O := (P.integral b hbV).1
      let y := transvectionPowerLift e hq hlt.ne' (b : F)
      have hyinv : y⁻¹ ∈ B :=
        ⟨-(b : F), P.O.neg_mem hbO, (transvectionPowerLift_neg e hq he hc hk hlt.ne' _).symm⟩
      refine ⟨y⁻¹, hyinv, rootWeylPowerLift e hq i₁ i₀ hlt.ne' b,
        oppositeSimpleRootWeyl_mem_integralMonomial e hq he hc hk hV hneg hr k hbV,
        y⁻¹, hyinv, ?_⟩
      have hb : -(↑(b⁻¹) : F) = t := by simp [b, hut]
      rw [rootWeylPowerLift, hb]
      change _ = y⁻¹ * (y * (transvectionPowerLift e hq hlt.ne t * y)) * y⁻¹
      group
  · intro n hn
    obtain ⟨v, c, hnc, hcV⟩ := Subgroup.mem_comap.mp
      (integralMonomial_le_slMonomialOn e hq he hc hk hV hneg (M.inv_mem hn))
    rcases lt_or_gt_of_ne (v.injective.ne hlt.ne) with hp | hm
    · left
      rintro _ ⟨t, ht, rfl⟩
      simpa only [inv_inv] using conj_transvectionPowerLift_mem_liftedIwahori e hq he hc hk P
        hV hD hnc hcV hlt.ne (Or.inl ⟨hp, ht⟩)
    · right
      rintro _ ⟨t, ht, rfl⟩
      simpa only [inv_inv] using conj_transvectionPowerLift_mem_liftedIwahori e hq he hc hk P
        hV hD hnc hcV hlt.ne' (Or.inl ⟨hm, ht⟩)

include hr hone hloc in
/-- The generated subgroup lies in the union of the double cosets of the lifted Iwahori-type
subgroup through the generated monomial subgroup. -/
theorem iwahoriWeylClosure_subset_doubleCosets :
    (iwahoriWeylClosure e hq he hc hk P hV hD : Set W) ⊆
      doubleCosets (liftedIwahori e hq he hc hk P hV hD)
        (integralMonomial e hq he hc hk hV (P.neg_one_mem hone hloc)) := by
  have hneg := P.neg_one_mem hone hloc
  let I := liftedIwahori e hq he hc hk P hV hD
  let T := integralTorus e hq he hc hk hV
  have hTI : T ≤ I := integralTorus_le_liftedIwahori e hq he hc hk P hV hD
  have hsub : (iwahoriWeylClosure e hq he hc hk P hV hD : Set W) ⊆
      Subgroup.closure ((I : Set W) ∪ (T : Set W) ∪
        Set.range (powerMonomialLiftData e hq he).simpleWeyl) :=
    Subgroup.closure_mono (Set.union_subset_union_left _ Set.subset_union_left)
  refine hsub.trans (generated_subset_doubleCosets T
    (integralTorus_le_integralMonomial e hq he hc hk hV hneg) ?_ _ ?_ ?_)
  · intro h hh u hu
    exact I.mul_mem (I.mul_mem (hTI hh) hu) (I.inv_mem (hTI hh))
  · rintro _ ⟨k, rfl⟩ g hg
    exact simpleWeyl_mul_mem_doubleCosets e hq he hc hk P hV hD hr hone hloc k hg
  · rintro _ ⟨k, rfl⟩
    refine ⟨((powerMonomialLiftData e hq he).simpleWeyl k *
      (powerMonomialLiftData e hq he).simpleWeyl k)⁻¹, T.inv_mem ?_, by group⟩
    rw [powSimpleWeyl_sq e hq he hc hk]
    exact rootCorootPowerLift_mem_integralTorus e hq he hc hk hV hr _ hneg

include hr hone hloc in
/-- The projection is injective on the subgroup generated by the lifted Iwahori-type subgroup
and the simple Weyl lifts. -/
theorem eq_one_of_mem_iwahoriWeylClosure {g : W}
    (hg : g ∈ iwahoriWeylClosure e hq he hc hk P hV hD) (h1 : q g = 1) : g = 1 := by
  have hneg := P.neg_one_mem hone hloc
  let I := liftedIwahori e hq he hc hk P hV hD
  obtain ⟨u, hu, m, hm, v, hv, rfl⟩ :=
    iwahoriWeylClosure_subset_doubleCosets e hq he hc hk P hV hD hr hone hloc hg
  have hqm : q m = q (u⁻¹ * v⁻¹) := by
    rw [map_mul, map_inv, map_inv]
    rw [map_mul, map_mul] at h1
    calc
      q m = (q u)⁻¹ * (q u * q m * q v) * (q v)⁻¹ := by group
      _ = _ := by rw [h1]; group
  obtain ⟨w, d, hmd, hd⟩ := Subgroup.mem_comap.mp
    (integralMonomial_le_slMonomialOn e hq he hc hk hV hneg hm)
  have hmd' : toGL (q (u⁻¹ * v⁻¹)) = monomialRepresentative w d := by
    rw [← hqm]
    exact hmd
  have hw : w = 1 := perm_eq_one_of_mem_liftedIwahori e hq he hc hk P hV hD hone
    (I.mul_mem (I.inv_mem hu) (I.inv_mem hv)) hmd' hd
  rw [hw] at hmd
  have hmI := integralTorus_le_liftedIwahori e hq he hc hk P hV hD
    (mem_integralTorus_of_mem_integralMonomial e hq he hc hk hV hneg hr hm hmd)
  exact eq_one_of_mem_liftedIwahori e hq he hc hk P hV hD (I.mul_mem (I.mul_mem hu hmI) hv) h1

include hone hloc in
/-- Every canonical root lift with integral parameter lies in the generated subgroup. -/
theorem transvectionPowerLift_mem_iwahoriWeylClosure {i j : Fin (r + 1)} (hij : i ≠ j) {t : F}
    (ht : t ∈ P.O) :
    transvectionPowerLift e hq hij t ∈ iwahoriWeylClosure e hq he hc hk P hV hD := by
  have hneg := P.neg_one_mem hone hloc
  let Γ := iwahoriWeylClosure e hq he hc hk P hV hD
  have hI := liftedIwahori_le_iwahoriWeylClosure e hq he hc hk P hV hD
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hI (upperTransvectionPowerLift_mem_liftedIwahori e hq he hc hk P hV hD hlt ht)
  · let w := Equiv.swap i j
    let m := (powerMonomialLiftData e hq he).weylLift w
    have hmM := weylLift_mem_integralMonomial e hq he hc hk hV hneg w
    have hmΓ : m ∈ Γ := integralMonomial_le_iwahoriWeylClosure e hq he hc hk P hV hD hneg hmM
    obtain ⟨d, hd⟩ := weylMatrix_monomial (F := F) w
    have hd' : toGL (q m) = monomialRepresentative w d :=
      (congrArg toGL ((powerMonomialLiftData e hq he).weylLift_projects w)).trans hd
    obtain ⟨w', d', hmd', hdV⟩ := Subgroup.mem_comap.mp
      (integralMonomial_le_slMonomialOn e hq he hc hk hV hneg hmM)
    have hdd : d = d' := (monomialRepresentative_injective (hd'.symm.trans hmd')).2
    have hcV : d j / d i ∈ P.V := by
      rw [hdd]
      exact P.V.div_mem (hdV j) (hdV i)
    let s : F := (((d j / d i)⁻¹ : Fˣ) : F) * t
    have hs : s ∈ P.O := P.O.mul_mem (P.integral _ hcV).2 ht
    have hcs : ((d j / d i : Fˣ) : F) * s = t := by
      simp only [s]
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hcj := conj_transvectionPowerLift e hq hc hk m hgt.ne (w.injective.ne hgt.ne) _
      (monomial_conj_transvection (q m) w d hd' hgt.ne) s
    simp only [hcs, w, Equiv.swap_apply_left, Equiv.swap_apply_right] at hcj
    rw [← hcj]
    exact Γ.mul_mem (Γ.mul_mem hmΓ
      (hI (upperTransvectionPowerLift_mem_liftedIwahori e hq he hc hk P hV hD hgt hs)))
      (Γ.inv_mem hmΓ)

end Closure

end Langlands.KazhdanPatterson
