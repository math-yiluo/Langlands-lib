import Langlands.Endoscopy.Weighted.DiagramRegularWeyl
import Langlands.Endoscopy.Weighted.DiagramPinnedNormalizerProof
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.AlgebraicGeometry.GroupSchemeShear
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompletedProof

/-! # Weyl transport of regular twisted torus points: proof -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.DiagramRegularWeylProof

open Langlands.Endoscopy

section Abstract

variable {G X : Type*} [Group G] (B : TwistedSpace G X)

/-- The defining property of the automorphism attached to an origin. -/
theorem left_ad (δ : X) (x : G) : B.left (B.ad δ x) δ = B.right δ x :=
  (B.chart δ).apply_symm_apply (B.right δ x)

/-- Conjugation of the point with coordinate `y`. -/
theorem conj_left (δ : X) (x y : G) :
    B.conj x (B.left y δ) = B.left (x⁻¹ * y * B.ad δ x) δ := by
  rw [TwistedSpace.conj, ← B.mul_left, B.commute, ← left_ad, ← B.mul_left]

theorem left_inj (δ : X) {x y : G} : B.left x δ = B.left y δ ↔ x = y :=
  ⟨fun h => (B.left_bijective δ).1 h, fun h => h ▸ rfl⟩

theorem mem_centralizer_left (δ : X) (x y : G) :
    x ∈ B.centralizer (B.left y δ) ↔ x⁻¹ * y * B.ad δ x = y := by
  change B.conj x (B.left y δ) = B.left y δ ↔ _
  rw [conj_left, left_inj]

/-- Conjugating a point conjugates its centralizer. -/
theorem conj_mem_centralizer_conj {p : X} {z : G} (g : G) (hz : z ∈ B.centralizer p) :
    g⁻¹ * z * g ∈ B.centralizer (B.conj g p) := by
  change B.conj (g⁻¹ * z * g) (B.conj g p) = B.conj g p
  rw [B.conj_mul, B.conj_mul, ← B.conj_mul g g⁻¹, mul_inv_cancel]
  have h1 : B.conj 1 p = p := (B.centralizer p).one_mem
  have hz' : B.conj z p = p := hz
  rw [h1, hz']

theorem mem_centralizer_of_conj {p : X} {z : G} (g : G)
    (hz : z ∈ B.centralizer (B.conj g p)) : g * z * g⁻¹ ∈ B.centralizer p := by
  have h := conj_mem_centralizer_conj B g⁻¹ hz
  have hp : B.conj g⁻¹ (B.conj g p) = p := by
    rw [← B.conj_mul, mul_inv_cancel]
    exact (B.centralizer p).one_mem
  rw [hp, inv_inv] at h
  exact h

variable {C T U : Type*} [Group C] [Group T] [Group U]

/-- The inverse image of the torus is the torus of the cover, by the
commutator argument with a central kernel of bounded exponent. -/
theorem comap_eq (hT : ∀ x y : T, x * y = y * x) (v : C →* G) (i : T →* G)
    (R : Subgroup C) (hRv : R.map v ≤ i.range)
    (hker : ∀ z, v z = 1 → ∀ c, Commute z c)
    (N : ℕ) (hpow : ∀ z, v z = 1 → z ^ N = 1)
    (hdiv : ∀ r ∈ R, ∃ s ∈ R, s ^ N = r)
    (hself : ∀ c, (∀ r ∈ R, Commute c r) → c ∈ R) :
    i.range.comap v = R := by
  apply le_antisymm
  · intro c hc
    obtain ⟨t, ht⟩ := hc
    apply hself
    intro r hr
    obtain ⟨s, hs, rfl⟩ := hdiv r hr
    set z := c * s * c⁻¹ * s⁻¹ with hzdef
    have hzv : v z = 1 := by
      obtain ⟨t', ht'⟩ := hRv ⟨s, hs, rfl⟩
      simp only [hzdef, map_mul, map_inv, ← ht, ← ht']
      rw [← map_mul, hT t t', map_mul]
      group
    have hzc := hker z hzv
    have key : ∀ n : ℕ, c * s ^ n * c⁻¹ * (s ^ n)⁻¹ = z ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc c * s ^ (n + 1) * c⁻¹ * (s ^ (n + 1))⁻¹
            = c * s ^ n * c⁻¹ * (z * (s ^ n)⁻¹) := by rw [hzdef]; group
          _ = c * s ^ n * c⁻¹ * ((s ^ n)⁻¹ * z) := by rw [(hzc (s ^ n)⁻¹).eq]
          _ = z ^ (n + 1) := by rw [pow_succ, ← ih]; group
    have h1 : c * s ^ N * c⁻¹ * (s ^ N)⁻¹ = 1 := by rw [key, hpow z hzv]
    change c * s ^ N = s ^ N * c
    calc c * s ^ N = c * s ^ N * c⁻¹ * (s ^ N)⁻¹ * (s ^ N * c) := by group
      _ = s ^ N * c := by rw [h1, one_mul]
  · intro r hr
    exact hRv ⟨r, hr, rfl⟩

theorem comm_i (hT : ∀ x y : T, x * y = y * x) (i : T →* G) (x y : T) :
    i x * i y = i y * i x := by
  rw [← map_mul, hT, map_mul]

theorem comm_of_mem {H : Subgroup G} (h : IsMulCommutative H) {x y : G} (hx : x ∈ H)
    (hy : y ∈ H) : x * y = y * x :=
  congrArg Subtype.val (h.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

theorem q_eq_iff (q : T →* U) (α : T →* T) (hq : ∀ x, q x = 1 ↔ ∃ y, x = y * (α y)⁻¹)
    (x y : T) : q x = q y ↔ ∃ z, x * y⁻¹ = z * (α z)⁻¹ := by
  rw [← hq, map_mul, map_inv, mul_inv_eq_one]

/-- An element of the fixed Weyl set commutes with the twisting automorphism. -/
theorem weyl_comm_alpha (δ : X) {v : C →* G} {i : T →* G} {R : Subgroup C} {α : T →* T}
    (hi : Function.Injective i) (hα : ∀ x, i (α x) = B.ad δ (i x))
    (hv : ∀ c, B.ad δ (v c) = v c) {w : MulAut T} (hw : w ∈ diagramFixedWeyl R v i) (x : T) :
    w (α x) = α (w x) := by
  obtain ⟨n, -, hn⟩ := hw
  apply hi
  rw [hn, hα, hα, hn, MulAut.conj_apply, MulAut.conj_apply]
  simp only [map_mul, map_inv, hv]

theorem weyl_q (δ : X) {v : C →* G} {i : T →* G} {q : T →* U} {R : Subgroup C}
    {α : T →* T} (hi : Function.Injective i) (hα : ∀ x, i (α x) = B.ad δ (i x))
    (hv : ∀ c, B.ad δ (v c) = v c) (hq : ∀ x, q x = 1 ↔ ∃ y, x = y * (α y)⁻¹)
    {w : MulAut T} (hw : w ∈ diagramFixedWeyl R v i) {x : T} (hx : q x = 1) : q (w x) = 1 := by
  obtain ⟨y, rfl⟩ := (hq x).1 hx
  rw [hq]
  exact ⟨w y, by rw [map_mul, map_inv, weyl_comm_alpha B δ hi hα hv hw]⟩

theorem weyl_preserves (δ : X) {v : C →* G} {i : T →* G} {q : T →* U} {R : Subgroup C}
    {α : T →* T} (hi : Function.Injective i) (hα : ∀ x, i (α x) = B.ad δ (i x))
    (hv : ∀ c, B.ad δ (v c) = v c) (hq : ∀ x, q x = 1 ↔ ∃ y, x = y * (α y)⁻¹) :
    ∀ w ∈ diagramFixedWeyl R v i, ∀ x y, q x = q y → q (w x) = q (w y) := by
  intro w hw x y h
  have h1 : q (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have h2 := weyl_q B δ hi hα hv hq hw h1
  rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one] at h2
  exact h2

theorem i_mem_centralizer (δ : X) (hT : ∀ x y : T, x * y = y * x) {i : T →* G}
    {α : T →* T} (hα : ∀ x, i (α x) = B.ad δ (i x)) {n : T} (hn : α n = n) (a : T) :
    i n ∈ B.centralizer (B.left (i a) δ) := by
  rw [mem_centralizer_left, ← hα, hn, mul_assoc, comm_i hT i a n, ← mul_assoc, inv_mul_cancel,
    one_mul]

/-- A commutative centralizer of a twisted torus point lies in the torus. -/
theorem centralizer_le (δ : X) (hT : ∀ x y : T, x * y = y * x) {i : T →* G} {α : T →* T}
    (hα : ∀ x, i (α x) = B.ad δ (i x)) (N : Set T) (hN : ∀ n ∈ N, α n = n)
    (hcent : ∀ g, (∀ n ∈ N, Commute g (i n)) → g ∈ i.range) (a : T)
    (hZ : IsMulCommutative (B.centralizer (B.left (i a) δ))) :
    B.centralizer (B.left (i a) δ) ≤ i.range := fun g hg =>
  hcent g fun n hn => comm_of_mem hZ hg (i_mem_centralizer B δ hT hα (hN n hn) a)

theorem conj_mem_range_of (hT : ∀ x y : T, x * y = y * x) {i : T →* G} (N : Set T)
    (hcent : ∀ g, (∀ n ∈ N, Commute g (i n)) → g ∈ i.range) (g : G)
    (hg : ∀ n ∈ N, g⁻¹ * i n * g ∈ i.range) (x : T) : g * i x * g⁻¹ ∈ i.range := by
  apply hcent
  intro m hm
  obtain ⟨t, ht⟩ := hg m hm
  have e : i m = g * i t * g⁻¹ := by rw [ht]; group
  show g * i x * g⁻¹ * i m = i m * (g * i x * g⁻¹)
  rw [e]
  calc g * i x * g⁻¹ * (g * i t * g⁻¹) = g * (i x * i t) * g⁻¹ := by group
    _ = g * (i t * i x) * g⁻¹ := by rw [comm_i hT]
    _ = g * i t * g⁻¹ * (g * i x * g⁻¹) := by group

/-- The automorphism of `T` induced by conjugation with an element normalizing
the image of an injective homomorphism. -/
def conjAut {i : T →* G} (hi : Function.Injective i) (g : G)
    (h1 : ∀ x, ∃ y, i y = g * i x * g⁻¹) (h2 : ∀ x, ∃ y, i y = g⁻¹ * i x * g) : MulAut T where
  toFun x := (h1 x).choose
  invFun x := (h2 x).choose
  left_inv x := hi (by
    show i (h2 (h1 x).choose).choose = i x
    rw [(h2 _).choose_spec, (h1 x).choose_spec]; group)
  right_inv x := hi (by
    show i (h1 (h2 x).choose).choose = i x
    rw [(h1 _).choose_spec, (h2 x).choose_spec]; group)
  map_mul' x y := hi (by
    show i (h1 (x * y)).choose = i ((h1 x).choose * (h1 y).choose)
    rw [(h1 (x * y)).choose_spec, map_mul i (h1 x).choose (h1 y).choose, (h1 x).choose_spec,
      (h1 y).choose_spec, map_mul i x y]
    group)

theorem conjAut_apply {i : T →* G} (hi : Function.Injective i) (g : G)
    (h1 : ∀ x, ∃ y, i y = g * i x * g⁻¹) (h2 : ∀ x, ∃ y, i y = g⁻¹ * i x * g) (x : T) :
    i (conjAut hi g h1 h2 x) = g * i x * g⁻¹ :=
  (h1 x).choose_spec

theorem map_conj_eq {v : C →* G} {i : T →* G} {R : Subgroup C} (hR : i.range.comap v = R)
    (n : C) (h1 : ∀ x, v n * i x * (v n)⁻¹ ∈ i.range)
    (h2 : ∀ x, (v n)⁻¹ * i x * v n ∈ i.range) :
    R.map (MulAut.conj n).toMonoidHom = R := by
  subst hR
  apply le_antisymm
  · rintro _ ⟨c, ⟨t, ht⟩, rfl⟩
    show v (n * c * n⁻¹) ∈ i.range
    rw [map_mul, map_mul, map_inv, ← ht]
    exact h1 t
  · rintro c ⟨t, ht⟩
    refine ⟨n⁻¹ * c * n, ?_, ?_⟩
    · show v (n⁻¹ * c * n) ∈ i.range
      rw [map_mul, map_mul, map_inv, ← ht]
      exact h2 t
    · show n * (n⁻¹ * c * n) * n⁻¹ = c
      group

/-- A transporter between two regular twisted torus points acts on the torus
by a fixed Weyl element matching the two quotient coordinates. -/
theorem transport (δ : X) (hT : ∀ x y : T, x * y = y * x) {v : C →* G} {i : T →* G}
    {q : T →* U} {R : Subgroup C} {α : T →* T} (hi : Function.Injective i)
    (hα : ∀ x, i (α x) = B.ad δ (i x)) (hq : ∀ x, q x = 1 ↔ ∃ y, x = y * (α y)⁻¹)
    (hv : ∀ c, B.ad δ (v c) = v c) (hR : i.range.comap v = R) (N : Set T)
    (hN : ∀ n ∈ N, α n = n) (hcent : ∀ g, (∀ n ∈ N, Commute g (i n)) → g ∈ i.range)
    (hlift : ∀ g, (∀ x, g * i x * g⁻¹ ∈ i.range) → (∀ x, g⁻¹ * i x * g ∈ i.range) →
      (∀ x, B.ad δ (g * i x * g⁻¹) = g * i (α x) * g⁻¹) → ∃ n s, g = v n * i s)
    (a : T) (hZ : IsMulCommutative (B.centralizer (B.left (i a) δ))) (g : G) (b : T)
    (hg : B.conj g (B.left (i a) δ) = B.left (i b) δ) :
    ∃ w ∈ diagramFixedWeyl R v i, (∀ x, i (w x) = MulAut.conj g (i x)) ∧ q (w b) = q a := by
  have hgb : g⁻¹ * i a * B.ad δ g = i b := by rwa [conj_left, left_inj] at hg
  have hA : ∀ n ∈ N, i n ∈ B.centralizer (B.left (i a) δ) := fun n hn =>
    i_mem_centralizer B δ hT hα (hN n hn) a
  have hB : ∀ n ∈ N, i n ∈ B.centralizer (B.left (i b) δ) := fun n hn =>
    i_mem_centralizer B δ hT hα (hN n hn) b
  have hconjB : ∀ z ∈ B.centralizer (B.left (i b) δ), g * z * g⁻¹ ∈
      B.centralizer (B.left (i a) δ) := fun z hz =>
    mem_centralizer_of_conj B (p := B.left (i a) δ) g (by rw [hg]; exact hz)
  have hcA := centralizer_le B δ hT hα N hN hcent a hZ
  have step1 : ∀ n ∈ N, g * i n * g⁻¹ ∈ i.range := fun n hn => hcA (hconjB _ (hB n hn))
  have step2 : ∀ n ∈ N, g⁻¹ * i n * g ∈ i.range := by
    intro n hn
    apply hcent
    intro m hm
    have h := comm_of_mem hZ (hA n hn) (hconjB _ (hB m hm))
    show g⁻¹ * i n * g * i m = i m * (g⁻¹ * i n * g)
    calc g⁻¹ * i n * g * i m = g⁻¹ * (i n * (g * i m * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * i m * g⁻¹ * i n) * g := by rw [h]
      _ = i m * (g⁻¹ * i n * g) := by group
  have hn1 : ∀ x, g * i x * g⁻¹ ∈ i.range := conj_mem_range_of hT N hcent g step2
  have hn2 : ∀ x, g⁻¹ * i x * g ∈ i.range := by
    intro x
    have h := conj_mem_range_of hT N hcent g⁻¹ (by simpa only [inv_inv] using step1) x
    simpa only [inv_inv] using h
  have hθg : B.ad δ g = (i a)⁻¹ * g * i b := by rw [← hgb]; group
  have hθ : ∀ x, B.ad δ (g * i x * g⁻¹) = g * i (α x) * g⁻¹ := by
    intro x
    obtain ⟨t, ht⟩ := hn1 (α x)
    calc B.ad δ (g * i x * g⁻¹) = B.ad δ g * i (α x) * (B.ad δ g)⁻¹ := by
          simp only [map_mul, map_inv, hα]
      _ = (i a)⁻¹ * (g * (i b * i (α x) * (i b)⁻¹) * g⁻¹) * i a := by rw [hθg]; group
      _ = (i a)⁻¹ * (g * i (α x) * g⁻¹) * i a := by
          rw [comm_i hT i b (α x), mul_inv_cancel_right]
      _ = g * i (α x) * g⁻¹ := by
          rw [← ht, mul_assoc, comm_i hT i t a, ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨n, s, hgn⟩ := hlift g hn1 hn2 hθ
  obtain ⟨w, hw⟩ : ∃ w : MulAut T, ∀ x, i (w x) = g * i x * g⁻¹ :=
    ⟨conjAut hi g (fun x => MonoidHom.mem_range.1 (hn1 x))
      (fun x => MonoidHom.mem_range.1 (hn2 x)), conjAut_apply hi g _ _⟩
  have hwv : ∀ x, i (w x) = v n * i x * (v n)⁻¹ := by
    intro x
    rw [hw, hgn]
    calc v n * i s * i x * (v n * i s)⁻¹ = v n * (i s * i x) * (i s)⁻¹ * (v n)⁻¹ := by group
      _ = v n * i x * (v n)⁻¹ := by rw [comm_i hT i s x]; group
  have hvn1 : ∀ x, v n * i x * (v n)⁻¹ ∈ i.range := fun x => ⟨w x, hwv x⟩
  have hvn2 : ∀ x, (v n)⁻¹ * i x * v n ∈ i.range := by
    intro x
    obtain ⟨u, hu⟩ := hn2 x
    have hvn : v n = g * (i s)⁻¹ := by rw [hgn]; group
    rw [hvn]
    exact ⟨s * u * s⁻¹, by rw [map_mul, map_mul, map_inv, hu]; group⟩
  have hwW : w ∈ diagramFixedWeyl R v i :=
    ⟨n, map_conj_eq hR n hvn1 hvn2, fun x => by rw [hwv, MulAut.conj_apply]⟩
  have hwb : w b = a * w (α s * s⁻¹) := hi (by
    rw [hw b, map_mul i, hwv (α s * s⁻¹), ← hgb, hgn]
    simp only [map_mul, map_inv, hv, hα]
    group)
  have hq1 : q (α s * s⁻¹) = 1 := (hq _).2 ⟨s⁻¹, by rw [map_inv, inv_inv]; exact hT _ _⟩
  refine ⟨w, hwW, fun x => by rw [hw, MulAut.conj_apply], ?_⟩
  rw [hwb, map_mul, weyl_q B δ hi hα hv hq hwW hq1, mul_one]

/-- A fixed Weyl element preserving the quotient coordinate of a regular
twisted torus point is trivial. -/
theorem unique (δ : X) (hT : ∀ x y : T, x * y = y * x) {v : C →* G} {i : T →* G}
    {q : T →* U} {R : Subgroup C} {α : T →* T} (hi : Function.Injective i)
    (hα : ∀ x, i (α x) = B.ad δ (i x)) (hq : ∀ x, q x = 1 ↔ ∃ y, x = y * (α y)⁻¹)
    (hv : ∀ c, B.ad δ (v c) = v c) (N : Set T) (hN : ∀ n ∈ N, α n = n)
    (hcent : ∀ g, (∀ n ∈ N, Commute g (i n)) → g ∈ i.range) (a : T)
    (hZ : IsMulCommutative (B.centralizer (B.left (i a) δ))) :
    ∀ w ∈ diagramFixedWeyl R v i, q (w a) = q a → w = 1 := by
  intro w hw hwa
  have hcomm := weyl_comm_alpha B δ hi hα hv hw
  obtain ⟨n, -, hn⟩ := hw
  obtain ⟨y, hy⟩ := (q_eq_iff q α hq _ _).1 hwa
  obtain ⟨t, hwt⟩ : ∃ t, w t = y⁻¹ := ⟨w.symm y⁻¹, w.apply_symm_apply _⟩
  have hvn' : ∀ x, v n * i x = i (w x) * v n := fun x => by
    rw [hn x, MulAut.conj_apply]; group
  have e1 : w (α t) = (α y)⁻¹ := by rw [hcomm, hwt, map_inv]
  have e2 : w a = y * (α y)⁻¹ * a := by rw [← hy]; group
  have e3 : a * w (α t) = w (t * a) := by
    rw [map_mul w, hwt, e1, e2, hT a]; group
  have key : i a * (v n * i (α t)) = v n * i t * i a := by
    calc i a * (v n * i (α t)) = i (a * w (α t)) * v n := by
          rw [hvn' (α t), map_mul i]; group
      _ = i (w (t * a)) * v n := by rw [e3]
      _ = v n * i t * i a := by rw [← hvn', map_mul i]; group
  have hmem : v n * i t ∈ B.centralizer (B.left (i a) δ) := by
    rw [mem_centralizer_left, map_mul, hv, ← hα, mul_assoc, key]
    group
  obtain ⟨u, hu⟩ := centralizer_le B δ hT hα N hN hcent a hZ hmem
  have hvn : v n = i (u * t⁻¹) := by rw [map_mul, map_inv, hu]; group
  ext x
  apply hi
  rw [MulAut.one_apply, hn x, MulAut.conj_apply, hvn, comm_i hT i _ x, mul_inv_cancel_right]

/-- The group-theoretic core: parts two and three of the statement on
geometric points. -/
theorem core (hT : ∀ x y : T, x * y = y * x) (δ : X) (v : C →* G) (i : T →* G)
    (q : T →* U) (R : Subgroup C) (α : T →* T) (hi : Function.Injective i)
    (hα : ∀ x, i (α x) = B.ad δ (i x)) (hq : ∀ x, q x = 1 ↔ ∃ y, x = y * (α y)⁻¹)
    (hv : ∀ c, B.ad δ (v c) = v c) (hR : i.range.comap v = R) (N : Set T)
    (hN : ∀ n ∈ N, α n = n) (hcent : ∀ g, (∀ n ∈ N, Commute g (i n)) → g ∈ i.range)
    (hlift : ∀ g, (∀ x, g * i x * g⁻¹ ∈ i.range) → (∀ x, g⁻¹ * i x * g ∈ i.range) →
      (∀ x, B.ad δ (g * i x * g⁻¹) = g * i (α x) * g⁻¹) → ∃ n s, g = v n * i s) :
    (∀ w ∈ diagramFixedWeyl R v i, ∀ x y, q x = q y → q (w x) = q (w y)) ∧
    ∀ a, IsMulCommutative (B.centralizer (B.left (i a) δ)) →
      B.centralizer (B.left (i a) δ) ≤ i.range ∧
      (∀ g b, B.conj g (B.left (i a) δ) = B.left (i b) δ →
        ∃ w ∈ diagramFixedWeyl R v i, (∀ x, i (w x) = MulAut.conj g (i x)) ∧ q (w b) = q a) ∧
      ∀ w ∈ diagramFixedWeyl R v i, q (w a) = q a → w = 1 :=
  ⟨weyl_preserves B δ hi hα hv hq, fun a hZ =>
    ⟨centralizer_le B δ hT hα N hN hcent a hZ,
      fun g b hg => transport B δ hT hi hα hq hv hR N hN hcent hlift a hZ g b hg,
      unique B δ hT hi hα hq hv N hN hcent a hZ⟩⟩

end Abstract

section Geometric

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj ValuativeRel

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

theorem torus_comm (D : DiagramReference F) (x y : affinePoints D.T.toGrp 𝔸) :
    x * y = y * x :=
  mul_comm x y

theorem t_injective (D : DiagramReference F) :
    Function.Injective (affinePointsTarget D.T.toGrp D.t 𝔸) := by
  have : Mono D.t.hom.hom := IsClosedSubgroup.mono_overHom D.maxT.2.1
  intro x y h
  exact (cancel_mono D.t.hom.hom).1 h

theorem t_alpha (D : DiagramReference F) (x : affinePoints D.T.toGrp 𝔸) :
    affinePointsTarget D.T.toGrp D.t 𝔸 (affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 x) =
      D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (affinePointsTarget D.T.toGrp D.t 𝔸 x) := by
  have h := congrArg (fun f => f.hom.hom) D.restrict
  simp only [Grp.comp_hom_hom] at h
  simp only [affinePointsTarget_apply, Category.assoc, h]

theorem v_fixed (D : DiagramReference F) (c : D.C.affinePoints 𝔸) :
    D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 c) =
      D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 c := by
  have h : (D.p ≫ D.i ≫ D.incl) ≫ D.θ.asIso.hom = D.p ≫ D.i ≫ D.incl := by
    rw [Category.assoc, Category.assoc,
      FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed D.neutral]
  have h' := congrArg (fun f => f.hom.hom) h
  simp only [affinePointsTarget_apply, Category.assoc]
  exact congrArg (fun f => c ≫ f) h'

theorem ad_eq {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints 𝔸) X} (O : DiagramOrigin Z B) (x : D.G.affinePoints 𝔸) :
    B.ad O.δ x = D.G.affinePointsTarget D.θ.asIso.hom 𝔸 x :=
  DFunLike.congr_fun O.action x

theorem incl_mono (D : DiagramReference F) : Mono D.incl.hom.hom := by
  obtain ⟨-, C', f, j, ⟨hf, -⟩, hj, hji⟩ := D.neutral
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  rw [← hji, Grp.comp_hom_hom]
  exact mono_comp _ _

theorem kernel_p (D : DiagramReference F) (z : D.C.affinePoints 𝔸)
    (hz : D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 z = 1) : z ≫ D.p.hom.hom = 1 := by
  have := incl_mono D
  rw [← D.cover.comp_eq_one_iff]
  apply (cancel_mono D.incl.hom.hom).mp
  rw [affinePointsTarget_apply] at hz
  simpa only [Grp.comp_hom_hom, Category.assoc, MonObj.one_comp] using hz

theorem kernel_central (D : DiagramReference F) (z : D.C.affinePoints 𝔸)
    (hz : D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 z = 1) (c : D.C.affinePoints 𝔸) :
    Commute z c := by
  have h := D.cover.isSimplyConnectedCover.isCentralIsogeny.mem_center_of_comp_eq_one
    (kernel_p D z hz)
  simpa using h _ (𝟙 _) c

theorem kernel_pow (D : DiagramReference F) : ∃ N : ℕ, 0 < N ∧ ∀ z : D.C.affinePoints 𝔸,
    D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 z = 1 → z ^ N = 1 := by
  obtain ⟨N, hN, h⟩ := D.cover.isSimplyConnectedCover.isCentralIsogeny.exists_pow_eq_one_kernel
  refine ⟨N, hN, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ :=
    SubgroupFunctor.mem_range.1 ((mem_range_kernelι_iff D.p z).2 (kernel_p D z hz))
  rw [← hy, ← MonObj.pow_comp, h, MonObj.one_comp]

theorem pi_units_divisible {K : Type*} [Field K] [IsAlgClosed K] {I : Type*} {N : ℕ}
    (hN : 0 < N) (x : I → Kˣ) : ∃ y, y ^ N = x := by
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq ((x i : Kˣ) : K) hN
  have hz0 : ∀ i, z i ≠ 0 := fun i h => (x i).ne_zero (by rw [← hz i, h, zero_pow hN.ne'])
  refine ⟨fun i => Units.mk0 (z i) (hz0 i), funext fun i => Units.ext ?_⟩
  simp [hz i]

theorem divisible_of_equiv {M : Type*} [Group M] {K : Type*} [Field K] [IsAlgClosed K]
    {I : Type*} (e : M ≃* (I → Kˣ)) {N : ℕ} (hN : 0 < N) (x : M) : ∃ y, y ^ N = x := by
  obtain ⟨y, hy⟩ := pi_units_divisible hN (e x)
  exact ⟨e.symm y, by rw [← map_pow, hy, MulEquiv.symm_apply_apply]⟩

theorem rationalPoints_divisible {K : Type u} [Field K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (hG : IsSplitTorus G) {N : ℕ} (hN : 0 < N)
    (x : rationalPoints G) : ∃ y, y ^ N = x := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hG
  exact divisible_of_equiv (K := K)
    ((isoPointsEquiv e _).trans (splitTorus.affinePointsEquiv I (𝟙 _))) hN x

theorem torus_divisible (D : DiagramReference F) {N : ℕ} (hN : 0 < N)
    (r : D.C.affinePoints 𝔸) (hr : r ∈ (affinePointsTarget D.R.toGrp D.r 𝔸).range) :
    ∃ s ∈ (affinePointsTarget D.R.toGrp D.r 𝔸).range, s ^ N = r := by
  have : IsAlgClosed (SeparableClosure F) := IsSepClosed.isAlgClosed_of_perfectField _
  obtain ⟨x, rfl⟩ := hr
  have hs := GaloisPinningData.isSplitTorus_separableClosure D.R D.maxR.1
  let e := GaloisPointComparison.baseChangeCoeffEquiv F (SeparableClosure F) D.R.toGrp
  obtain ⟨y, hy⟩ := rationalPoints_divisible (K := SeparableClosure F)
    (G := GaloisPointComparison.baseChanged F (SeparableClosure F) D.R.toGrp) hs hN (e.symm x)
  refine ⟨affinePointsTarget D.R.toGrp D.r 𝔸 (e y), ⟨_, rfl⟩, ?_⟩
  rw [← map_pow, ← map_pow, hy, MulEquiv.apply_symm_apply]

theorem fixes_of_commute {K : Type u} [Field K] [IsAlgClosed K]
    {H G : GroupScheme (Spec (CommRingCat.of K))} [IsReduced H.X.left]
    [LocallyOfFiniteType H.X.hom] [IsSeparated G.X.hom] (j : H ⟶ G) (g : rationalPoints G)
    (hg : ∀ y : rationalPoints H, Commute g (rationalPoints.map j y)) :
    j ≫ (G.innerIso g).hom = j := by
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro y
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    mul_inv_eq_iff_eq_mul]
  exact hg y

theorem torus_self (D : DiagramReference F) (c : D.C.affinePoints 𝔸)
    (hc : ∀ r ∈ (affinePointsTarget D.R.toGrp D.r 𝔸).range, Commute c r) :
    c ∈ (affinePointsTarget D.R.toGrp D.r 𝔸).range := by
  have : IsAlgClosed (SeparableClosure F) := IsSepClosed.isAlgClosed_of_perfectField _
  let K := SeparableClosure F
  let eC := GaloisPointComparison.baseChangeCoeffEquiv F K D.C
  let eR := GaloisPointComparison.baseChangeCoeffEquiv F K D.R.toGrp
  let RK := (CommGroupScheme.baseChange (GaloisPointComparison.baseMap F K)).obj D.R
  let rK : RK.toGrp ⟶ GaloisPointComparison.baseChanged F K D.C :=
    (GroupScheme.baseChange (GaloisPointComparison.baseMap F K)).map D.r
  have hC := D.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hC.smooth
  have := hC.isAffineHom
  have hmax := maximalTorusBaseChangeForward F K D.C D.R D.r D.maxR
  have hred := connectedReductiveFieldExtensionStatement F K D.C hC
  have hcent := maximalTorusCentralizer K _ hred _ _ hmax
  have hsplit := GaloisPinningData.isSplitTorus_separableClosure D.R D.maxR.1
  have : Smooth RK.toGrp.X.hom := hsplit.smooth
  have := hred.isAffineHom
  have : IsReduced RK.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      RK.toGrp.X.hom
  have hmap : ∀ y : rationalPoints RK.toGrp,
      affinePointsTarget D.R.toGrp D.r 𝔸 (eR y) = eC (rationalPoints.map rK y) :=
    fun y => (GaloisPointComparison.baseChangeCoeffEquiv_map F K D.r y).symm
  obtain ⟨c', rfl⟩ := eC.surjective c
  have h1 : rK ≫ ((GaloisPointComparison.baseChanged F K D.C).innerIso c').hom = rK := by
    refine fixes_of_commute rK c' fun y => ?_
    have h := (hc _ ⟨eR y, rfl⟩).map eC.symm
    rw [hmap y] at h
    simpa only [MulEquiv.symm_apply_apply] using h
  have h2 := (mem_torusCentralizer_base_iff (T := RK) rK c').2 h1
  rw [hcent] at h2
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.1 h2
  refine ⟨eR y, ?_⟩
  rw [hmap y]
  exact congrArg eC hy

theorem comap_torus (D : DiagramReference F) :
    (affinePointsTarget D.T.toGrp D.t 𝔸).range.comap
        (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸) =
      (affinePointsTarget D.R.toGrp D.r 𝔸).range := by
  obtain ⟨N, hN, hpow⟩ := kernel_pow D
  exact comap_eq (torus_comm D) _ _ _ D.weyl.torus (kernel_central D) N hpow
    (fun r hr => torus_divisible D hN r hr) (torus_self D)

theorem regular_cent (D : DiagramReference F) (hreg : HasFixedRegularDirection D.t D.α) :
    ∃ N : Set (affinePoints D.T.toGrp 𝔸),
      (∀ n ∈ N, affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 n = n) ∧
      (∀ g : D.G.affinePoints 𝔸, (∀ n ∈ N, Commute g (affinePointsTarget D.T.toGrp D.t 𝔸 n)) →
        g ∈ (affinePointsTarget D.T.toGrp D.t 𝔸).range) ∧
      ∀ n ∈ N, ∃ h : D.fixed.affinePoints 𝔸,
        affinePointsTarget D.T.toGrp D.t 𝔸 n = D.fixed.affinePointsTarget D.incl 𝔸 h := by
  have : IsAlgClosed (SeparableClosure F) := IsSepClosed.isAlgClosed_of_perfectField _
  let K := SeparableClosure F
  obtain ⟨ν, hνα, hνc⟩ := hreg
  let b := algebraBaseMap F K
  let TK := (CommGroupScheme.baseChange b).obj D.T
  let tK : TK.toGrp ⟶ (GroupScheme.baseChange b).obj D.G := (GroupScheme.baseChange b).map D.t
  let αK : TK.toGrp ⟶ TK.toGrp := (GroupScheme.baseChange b).map D.α.asIso.hom
  let eT := GaloisPointComparison.baseChangeCoeffEquiv F K D.T.toGrp
  let eG := GaloisPointComparison.baseChangeCoeffEquiv F K D.G
  let χ := CommGroupScheme.groupHom ν
  have hαmap : ∀ x : rationalPoints TK.toGrp,
      affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 (eT x) = eT (rationalPoints.map αK x) :=
    fun x => (GaloisPointComparison.baseChangeCoeffEquiv_map F K D.α.asIso.hom x).symm
  have htmap : ∀ x : rationalPoints TK.toGrp,
      affinePointsTarget D.T.toGrp D.t 𝔸 (eT x) = eG (rationalPoints.map tK x) :=
    fun x => (GaloisPointComparison.baseChangeCoeffEquiv_map F K D.t x).symm
  refine ⟨Set.range fun u : rationalPoints (Gm (Spec (CommRingCat.of K))).toGrp =>
    eT (rationalPoints.map χ u), ?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    rw [hαmap]
    congr 1
    change (u ≫ χ.hom.hom) ≫ αK.hom.hom = u ≫ χ.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom]
    exact congrArg (fun f => u ≫ f.hom.hom) hνα
  · intro g hg
    have hred := connectedReductiveFieldExtensionStatement F K D.G D.redG
    have := hred.isAffineHom
    have : Smooth (Gm (Spec (CommRingCat.of K))).toGrp.X.hom := isSplitTorus_gm.smooth
    have : IsReduced (Gm (Spec (CommRingCat.of K))).toGrp.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
        (Gm (Spec (CommRingCat.of K))).toGrp.X.hom
    obtain ⟨g', rfl⟩ := eG.surjective g
    have h1 : (χ ≫ tK) ≫ (((GroupScheme.baseChange b).obj D.G).innerIso g').hom = χ ≫ tK := by
      refine fixes_of_commute (χ ≫ tK) g' fun u => ?_
      have h := (hg _ ⟨u, rfl⟩).map eG.symm
      rw [htmap] at h
      have e : rationalPoints.map (χ ≫ tK) u = rationalPoints.map tK (rationalPoints.map χ u) := by
        rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
          Grp.comp_hom_hom, Category.assoc]
      rw [e]
      simpa only [MulEquiv.symm_apply_apply] using h
    have h2 := (mem_torusCentralizer_base_iff (T := Gm (Spec (CommRingCat.of K))) _ g').2 h1
    rw [show torusCentralizer (χ ≫ tK) = SubgroupFunctor.range tK from hνc.2.symm] at h2
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.1 h2
    refine ⟨eT y, ?_⟩
    rw [htmap]
    exact congrArg eG hy
  · rintro _ ⟨u, rfl⟩
    have : ConnectedSpace (Gm (Spec (CommRingCat.of K))).X.left := isSplitTorus_gm.connectedSpace
    have hfix : (χ ≫ tK) ≫ ((GroupScheme.baseChange b).mapAut D.G D.θ).asIso.hom = χ ≫ tK := by
      change (χ ≫ tK) ≫ (GroupScheme.baseChange b).map D.θ.asIso.hom = χ ≫ tK
      have e1 : tK ≫ (GroupScheme.baseChange b).map D.θ.asIso.hom = αK ≫ tK :=
        ((GroupScheme.baseChange b).map_comp D.t D.θ.asIso.hom).symm.trans
          ((congrArg (GroupScheme.baseChange b).map D.restrict).trans
            ((GroupScheme.baseChange b).map_comp _ _))
      rw [Category.assoc, e1, ← Category.assoc]
      exact congrArg (· ≫ tK) hνα
    obtain ⟨ν', hν'⟩ := FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed
      (D.neutral.baseChange b) (χ ≫ tK) hfix
    refine ⟨GaloisPointComparison.baseChangeCoeffEquiv F K D.fixed (rationalPoints.map ν' u), ?_⟩
    rw [htmap, ← GaloisPointComparison.baseChangeCoeffEquiv_map]
    congr 1
    change (u ≫ χ.hom.hom) ≫ tK.hom.hom = (u ≫ ν'.hom.hom) ≫ _
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hν']

theorem exists_factor_of_normalizes {K : Type u} [Field K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsSeparated G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} [Smooth T.toGrp.X.hom]
    (t : T.toGrp ⟶ G) (hmono : Mono t.hom.hom)
    (hcent : torusCentralizer t = SubgroupFunctor.range t) (g : rationalPoints G)
    (hg : ∀ x : rationalPoints T.toGrp, ∃ y : rationalPoints T.toGrp,
      g * rationalPoints.map t x * g⁻¹ = rationalPoints.map t y) :
    ∃ σ : T.toGrp ⟶ T.toGrp, σ ≫ t = t ≫ (G.innerIso g).hom := by
  have : IsReduced (T.toGrp.X ⊗ T.toGrp.X).left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (T.toGrp.X ⊗ T.toGrp.X).hom
  have hle : SubgroupFunctor.range (t ≫ (G.innerIso g).hom) ≤ SubgroupFunctor.range t := by
    rw [← hcent]
    intro U x hx
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    apply (torusCentralizer t).comp_mem z
    rw [mem_torusCentralizer_iff_universal]
    change _ * _ = _ * _
    apply hom_ext_rationalPoints
    intro w
    rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc, Grp.comp_hom_hom,
      ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    obtain ⟨y, hy⟩ := hg (w ≫ CartesianMonoidalCategory.fst _ _)
    have hy' : g * ((w ≫ CartesianMonoidalCategory.fst _ _) ≫ t.hom.hom) * g⁻¹ =
        y ≫ t.hom.hom := hy
    rw [hy']
    have h := congrArg (rationalPoints.map t) (mul_comm y (w ≫ CartesianMonoidalCategory.snd _ _))
    simp only [map_mul] at h
    exact h
  exact ⟨_, SubgroupFunctor.IsRepresentedBy.liftOfLE_comp ⟨hmono, rfl⟩ _ hle⟩

theorem cancel_torus {S : Scheme.{u}} {T : CommGroupScheme S} {G : GroupScheme S}
    (t : T.toGrp ⟶ G) (hmono : Mono t.hom.hom) {H : GroupScheme S} {a b : H ⟶ T.toGrp}
    (h : a ≫ t = b ≫ t) : a = b :=
  Grp.hom_ext _ _ ((cancel_mono t.hom.hom).1 (by
    simpa only [Grp.comp_hom_hom] using congrArg (fun f => f.hom.hom) h))

theorem exists_normalizing {K : Type u} [Field K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsSeparated G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} [Smooth T.toGrp.X.hom]
    (t : T.toGrp ⟶ G) (hmono : Mono t.hom.hom)
    (hcent : torusCentralizer t = SubgroupFunctor.range t) (g : rationalPoints G)
    (hg : ∀ x : rationalPoints T.toGrp, ∃ y : rationalPoints T.toGrp,
      g * rationalPoints.map t x * g⁻¹ = rationalPoints.map t y)
    (hg' : ∀ x : rationalPoints T.toGrp, ∃ y : rationalPoints T.toGrp,
      g⁻¹ * rationalPoints.map t x * g = rationalPoints.map t y) :
    ∃ w : T ≅ T, IsNormalizingPoint t g w := by
  obtain ⟨σ, hσ⟩ := exists_factor_of_normalizes t hmono hcent g hg
  obtain ⟨τ, hτ⟩ := exists_factor_of_normalizes t hmono hcent g⁻¹
    (fun x => by simpa only [inv_inv] using hg' x)
  have h1 : σ ≫ τ = 𝟙 _ := cancel_torus t hmono (by
    rw [Category.assoc, hτ, ← Category.assoc, hσ, Category.assoc, ← innerIso_mul_hom,
      inv_mul_cancel, innerIso_one_hom, Category.comp_id, Category.id_comp])
  have h2 : τ ≫ σ = 𝟙 _ := cancel_torus t hmono (by
    rw [Category.assoc, hσ, ← Category.assoc, hτ, Category.assoc, ← innerIso_mul_hom,
      mul_inv_cancel, innerIso_one_hom, Category.comp_id, Category.id_comp])
  exact ⟨CommGroupScheme.isoOfGroupIso ⟨σ, τ, h1, h2⟩, hσ.symm⟩

theorem normalizing_comm {K : Type u} [Field K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsSeparated G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} [IsReduced T.toGrp.X.left]
    [LocallyOfFiniteType T.toGrp.X.hom]
    (t : T.toGrp ⟶ G) (hmono : Mono t.hom.hom) (θ : G ⟶ G) (θT : T ⟶ T)
    (hsq : t ≫ θ = CommGroupScheme.groupHom θT ≫ t) (g : rationalPoints G) (w : T ≅ T)
    (hw : IsNormalizingPoint t g w)
    (h3 : ∀ x : rationalPoints T.toGrp, rationalPoints.map θ (g * rationalPoints.map t x * g⁻¹) =
      g * rationalPoints.map θ (rationalPoints.map t x) * g⁻¹) :
    w.hom ≫ θT = θT ≫ w.hom := by
  have hs : (t ≫ (G.innerIso g).hom) ≫ θ = (t ≫ θ) ≫ (G.innerIso g).hom := by
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro x
    simp only [Grp.comp_hom_hom, ← Category.assoc]
    rw [comp_innerIso_hom, comp_innerIso_hom, constantPoint_self]
    exact h3 x
  rw [hw, hsq, Category.assoc, Category.assoc, hw, hsq] at hs
  have h4 : CommGroupScheme.groupHom w.hom ≫ CommGroupScheme.groupHom θT =
      CommGroupScheme.groupHom θT ≫ CommGroupScheme.groupHom w.hom :=
    cancel_torus t hmono (by simpa only [Category.assoc] using hs)
  exact congrArg Additive.ofMul h4

theorem pinned_lift {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (θ : p.Iso p) (m : ℕ) (hm : 0 < m)
    (hθm : (⟨θ.groupIso⟩ : Aut G) ^ m = 1) (j : J ⟶ G) (hj : IsConnectedFixed ⟨θ.groupIso⟩ j)
    (g : rationalPoints G)
    (hg : ∀ x : rationalPoints p.torus.toGrp, ∃ y : rationalPoints p.torus.toGrp,
      g * rationalPoints.map p.inclusion x * g⁻¹ = rationalPoints.map p.inclusion y)
    (hg' : ∀ x : rationalPoints p.torus.toGrp, ∃ y : rationalPoints p.torus.toGrp,
      g⁻¹ * rationalPoints.map p.inclusion x * g = rationalPoints.map p.inclusion y)
    (h3 : ∀ x : rationalPoints p.torus.toGrp,
      rationalPoints.map θ.groupIso.hom (g * rationalPoints.map p.inclusion x * g⁻¹) =
        g * rationalPoints.map θ.groupIso.hom (rationalPoints.map p.inclusion x) * g⁻¹) :
    ∃ (y : rationalPoints J) (s : rationalPoints p.torus.toGrp),
      g = rationalPoints.map j y * rationalPoints.map p.inclusion s := by
  have hmono : Mono p.inclusion.hom.hom := IsClosedSubgroup.mono_overHom p.isMaximalTorus.2.1
  have hcent := maximalTorusCentralizer K G p.isConnectedReductive p.torus p.inclusion
    p.isMaximalTorus
  have : Smooth p.torus.toGrp.X.hom := p.isSplitTorus.smooth
  have : IsReduced p.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      p.torus.toGrp.X.hom
  obtain ⟨w, hw⟩ := exists_normalizing p.inclusion hmono hcent g hg hg'
  have hc := normalizing_comm p.inclusion hmono θ.groupIso.hom θ.torusIso.hom θ.square g w hw h3
  obtain ⟨y, hy⟩ := (diagramPinnedNormalizer p θ m hm hθm j hj w).1 ⟨⟨g, hw⟩, hc⟩
  have h0 := hy.inv.mul hw
  rw [Iso.self_symm_id] at h0
  have h5 := (mem_torusCentralizer_base_iff p.inclusion _).2 (isNormalizingPoint_refl_iff.1 h0)
  rw [hcent] at h5
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.1 h5
  refine ⟨y, s, ?_⟩
  rw [show rationalPoints.map p.inclusion s = _ from hs, mul_inv_cancel_left]

theorem lift_fixed (D : DiagramReference F) (hpin : D.HasPinning)
    (hθ : ∃ m : ℕ, 0 < m ∧ D.θ ^ m = 1) (g : D.G.affinePoints 𝔸)
    (hg1 : ∀ x, g * affinePointsTarget D.T.toGrp D.t 𝔸 x * g⁻¹ ∈
      (affinePointsTarget D.T.toGrp D.t 𝔸).range)
    (hg2 : ∀ x, g⁻¹ * affinePointsTarget D.T.toGrp D.t 𝔸 x * g ∈
      (affinePointsTarget D.T.toGrp D.t 𝔸).range)
    (hg3 : ∀ x, D.G.affinePointsTarget D.θ.asIso.hom 𝔸
        (g * affinePointsTarget D.T.toGrp D.t 𝔸 x * g⁻¹) =
      g * D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (affinePointsTarget D.T.toGrp D.t 𝔸 x) * g⁻¹) :
    ∃ (y : D.fixed.affinePoints 𝔸) (s : affinePoints D.T.toGrp 𝔸),
      g = D.fixed.affinePointsTarget D.incl 𝔸 y * affinePointsTarget D.T.toGrp D.t 𝔸 s := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField _
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  have : IsAffineHom ((𝔹).obj D.G).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd D.G.X.hom (algebraBaseMap F Ω)))
  obtain ⟨p, θp, c, hθp, hc⟩ := hpin
  obtain ⟨m, hm, hθm⟩ := hθ
  have hA : (⟨θp.groupIso⟩ : Aut ((𝔹).obj D.G)) = (𝔹).mapAut D.G D.θ := by
    rw [hθp]; rfl
  have hj : IsConnectedFixed ⟨θp.groupIso⟩ ((𝔹).map D.incl) := by
    rw [hA]; exact D.neutral.baseChange _
  have hθm' : (⟨θp.groupIso⟩ : Aut ((𝔹).obj D.G)) ^ m = 1 := by
    rw [hA, ← map_pow, hθm, map_one]
  let TK := (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj D.T
  let tK : TK.toGrp ⟶ (𝔹).obj D.G := (𝔹).map D.t
  let eT : rationalPoints TK.toGrp ≃* affinePoints D.T.toGrp 𝔸 :=
    GaloisPointComparison.baseChangeCoeffEquiv F Ω D.T.toGrp
  let eG : rationalPoints ((𝔹).obj D.G) ≃* D.G.affinePoints 𝔸 :=
    GaloisPointComparison.baseChangeCoeffEquiv F Ω D.G
  have htmap : ∀ z : rationalPoints TK.toGrp,
      affinePointsTarget D.T.toGrp D.t 𝔸 (eT z) = eG (rationalPoints.map tK z) :=
    fun z => (GaloisPointComparison.baseChangeCoeffEquiv_map F Ω D.t z).symm
  have hpc : ∀ z : rationalPoints TK.toGrp, rationalPoints.map p.inclusion
      (rationalPoints.map (CommGroupScheme.groupHom c.hom) z) = rationalPoints.map tK z := by
    intro z
    change (z ≫ (CommGroupScheme.groupHom c.hom).hom.hom) ≫ p.inclusion.hom.hom =
      z ≫ tK.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom]
    exact congrArg (fun f => z ≫ f.hom.hom) hc
  have hsurj : ∀ x : rationalPoints p.torus.toGrp, ∃ z : rationalPoints TK.toGrp,
      rationalPoints.map p.inclusion x = rationalPoints.map tK z := by
    intro x
    refine ⟨rationalPoints.map (CommGroupScheme.groupHom c.inv) x, ?_⟩
    rw [← hpc]
    congr 1
    change x = (x ≫ (CommGroupScheme.groupHom c.inv).hom.hom) ≫
      (CommGroupScheme.groupHom c.hom).hom.hom
    rw [← comp_groupHom_comp, c.inv_hom_id]
    exact (Category.comp_id x).symm
  have hθK : ∀ y, eG (rationalPoints.map θp.groupIso.hom y) =
      D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (eG y) := by
    intro y
    rw [hθp]
    exact GaloisPointComparison.baseChangeCoeffEquiv_map F Ω D.θ.asIso.hom y
  have hconj : ∀ h : D.G.affinePoints 𝔸, (∀ x, h * affinePointsTarget D.T.toGrp D.t 𝔸 x * h⁻¹ ∈
      (affinePointsTarget D.T.toGrp D.t 𝔸).range) →
      ∀ x : rationalPoints p.torus.toGrp, ∃ y, eG.symm h * rationalPoints.map p.inclusion x *
        (eG.symm h)⁻¹ = rationalPoints.map p.inclusion y := by
    intro h hh x
    obtain ⟨z, hz⟩ := hsurj x
    obtain ⟨w, hw⟩ := hh (eT z)
    refine ⟨rationalPoints.map (CommGroupScheme.groupHom c.hom) (eT.symm w), ?_⟩
    rw [hpc, hz]
    apply eG.injective
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, ← htmap, ← htmap,
      MulEquiv.apply_symm_apply, hw]
  obtain ⟨g', rfl⟩ := eG.surjective g
  have h1 := hconj (eG g') hg1
  have h2 := hconj (eG g')⁻¹ (fun x => by rw [inv_inv]; exact hg2 x)
  simp only [MulEquiv.symm_apply_apply, map_inv, inv_inv] at h1 h2
  have h3 : ∀ x : rationalPoints p.torus.toGrp, rationalPoints.map θp.groupIso.hom
      (g' * rationalPoints.map p.inclusion x * g'⁻¹) =
        g' * rationalPoints.map θp.groupIso.hom (rationalPoints.map p.inclusion x) * g'⁻¹ := by
    intro x
    obtain ⟨z, hz⟩ := hsurj x
    apply eG.injective
    simp only [hz, map_mul eG, map_inv eG, hθK, ← htmap]
    exact hg3 (eT z)
  obtain ⟨y, s, hys⟩ := pinned_lift p θp m hm hθm' ((𝔹).map D.incl) hj g' h1 h2 h3
  obtain ⟨z, hz⟩ := hsurj s
  refine ⟨GaloisPointComparison.baseChangeCoeffEquiv F Ω D.fixed y, eT z, ?_⟩
  rw [hys, map_mul, hz, ← htmap]
  exact congrArg (· * _) (GaloisPointComparison.baseChangeCoeffEquiv_map F Ω D.incl y)

theorem weyl_lift (D : DiagramReference F) (hpin : D.HasPinning)
    (hreg : HasFixedRegularDirection D.t D.α) (hθ : ∃ m : ℕ, 0 < m ∧ D.θ ^ m = 1)
    (g : D.G.affinePoints 𝔸)
    (hg1 : ∀ x, g * affinePointsTarget D.T.toGrp D.t 𝔸 x * g⁻¹ ∈
      (affinePointsTarget D.T.toGrp D.t 𝔸).range)
    (hg2 : ∀ x, g⁻¹ * affinePointsTarget D.T.toGrp D.t 𝔸 x * g ∈
      (affinePointsTarget D.T.toGrp D.t 𝔸).range)
    (hg3 : ∀ x, D.G.affinePointsTarget D.θ.asIso.hom 𝔸
        (g * affinePointsTarget D.T.toGrp D.t 𝔸 x * g⁻¹) =
      g * D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (affinePointsTarget D.T.toGrp D.t 𝔸 x) * g⁻¹) :
    ∃ (n : D.C.affinePoints 𝔸) (s : affinePoints D.T.toGrp 𝔸),
      g = D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 n *
        affinePointsTarget D.T.toGrp D.t 𝔸 s := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField _
  obtain ⟨y, s, rfl⟩ := lift_fixed D hpin hθ g hg1 hg2 hg3
  obtain ⟨N, -, hcent, hN⟩ := regular_cent D hreg
  obtain ⟨c, e, hc, rfl⟩ := D.cover.isConnectedReductive.exists_central_mul_derived
    D.cover.isDerivedSubgroup Ω y
  have hπ := D.cover.isSimplyConnectedCover
  have : Surjective D.p.hom.hom.left := hπ.isCentralIsogeny.surjective
  have : LocallyOfFinitePresentation D.p.hom.hom.left :=
    hπ.isCentralIsogeny.locallyOfFinitePresentation
  have : IsFinite D.p.hom.hom.left := hπ.isCentralIsogeny.isFinite
  obtain ⟨n, rfl⟩ := affinePointsTarget_surjective_of_isAlgClosed Ω D.p e
  have hcomm : ∀ h : D.fixed.affinePoints 𝔸, Commute c h := fun h => by
    simpa using hc _ (𝟙 _) h
  obtain ⟨s₁, hs₁⟩ := hcent (D.fixed.affinePointsTarget D.incl 𝔸 c) fun m hm => by
    obtain ⟨h, hh⟩ := hN m hm
    rw [hh]
    exact (hcomm h).map _
  refine ⟨n, s₁ * s, ?_⟩
  have hv : D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 n =
      D.fixed.affinePointsTarget D.incl 𝔸
        (D.derived.affinePointsTarget D.i 𝔸 (D.C.affinePointsTarget D.p 𝔸 n)) := by
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  rw [(hcomm _).eq, map_mul (D.fixed.affinePointsTarget D.incl 𝔸)
    (D.derived.affinePointsTarget D.i 𝔸 (D.C.affinePointsTarget D.p 𝔸 n)) c, ← hs₁, ← hv,
    map_mul (affinePointsTarget D.T.toGrp D.t 𝔸) s₁ s, mul_assoc]

end Geometric

end Langlands.Endoscopy.Weighted.DiagramRegularWeylProof

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme DiagramRegularWeylProof
open scoped _root_.CategoryTheory.MonObj ValuativeRel

universe u v

/-- Weyl transport of regular twisted torus points in a pinned reference diagram. -/
theorem diagramRegularWeyl : DiagramRegularWeylStatement.{u, v} := by
  intro F _ _ _ _ _ D hpin hreg
  dsimp only
  intro Z X B O
  obtain ⟨m, hm, -, hθm⟩ := O.tame
  obtain ⟨N, hN, hcent, -⟩ := regular_cent D hreg
  have hα : ∀ x, affinePointsTarget D.T.toGrp D.t (CommAlgCat.of F (SeparableClosure F))
      (affinePointsTarget D.T.toGrp D.α.asIso.hom (CommAlgCat.of F (SeparableClosure F)) x) =
      B.ad O.δ (affinePointsTarget D.T.toGrp D.t (CommAlgCat.of F (SeparableClosure F)) x) :=
    fun x => (t_alpha D x).trans (ad_eq O _).symm
  have hv : ∀ c, B.ad O.δ (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl)
      (CommAlgCat.of F (SeparableClosure F)) c) =
      D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) (CommAlgCat.of F (SeparableClosure F)) c :=
    fun c => (ad_eq O _).trans (v_fixed D c)
  refine ⟨comap_torus D, core B (torus_comm D) O.δ _ _ (diagramExtensionPoints D.ξ) _ _
    (t_injective D) hα D.quotient.2 hv (comap_torus D) N hN hcent ?_⟩
  intro g h1 h2 h3
  refine weyl_lift D hpin hreg ⟨m, hm, hθm⟩ g h1 h2 fun x => ?_
  rw [← ad_eq O, h3 x, t_alpha D x]

end Langlands.Endoscopy.Weighted
