import Langlands.Endoscopy.Real.RealEllipticToralStatement

/-! # Compact conjugation and pinning changes along the opposition word -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin EllipticWord EllipticKostant EllipticSplitting

/-- A diagram-invariant change of the simple pinning lifts to a fixed torus point. -/
def RealEllipticDescentStatement : Prop :=
  ∀ (m : ℕ) [NeZero m] (c : Upper m → ℂˣ),
    (∀ a, EllipticWord.height m (coroot a) = 1 → c (swapLast m a) = c a) →
    ∃ t : Point (X m), t ∈ fixed (diagram m) ∧
      ∀ a, EllipticWord.height m (coroot a) = 1 → t (Multiplicative.ofAdd (root a)) = c a

namespace EllipticDescent

variable {m n : ℕ}

def pull (w : Y m ≃ₗ[ℤ] Y m) : X m →* X m where
  toFun x := Multiplicative.ofAdd (x.toAdd.comp w.toLinearMap)
  map_one' := rfl
  map_mul' _ _ := rfl

def move (w : Y m ≃ₗ[ℤ] Y m) : Point (X m) →* Point (X m) where
  toFun t := t.comp (pull w)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem move_mul (u v : Y m ≃ₗ[ℤ] Y m) (t : Point (X m)) :
    move (u * v) t = move u (move v t) := rfl

theorem move_one (t : Point (X m)) : move 1 t = t := rfl

theorem move_evaluate (w : Y m ≃ₗ[ℤ] Y m) (v : Y m) (z : ℂˣ) :
    move w (evaluate (pairing v) z) = evaluate (pairing (w v)) z := rfl

theorem pull_reflection (a : Upper m) (x : X m) :
    pull (reflection a) x = x / Multiplicative.ofAdd (root a) ^ x.toAdd (coroot a) := by
  apply Multiplicative.toAdd.injective
  change x.toAdd.comp (reflection a).toLinearMap = x.toAdd - x.toAdd (coroot a) • root a
  ext v
  change x.toAdd (reflectIn a v) = _
  rw [reflectIn, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_comm]

theorem move_reflection (a : Upper m) (t : Point (X m)) :
    move (reflection a) t = t / evaluate (exponent a) (t (Multiplicative.ofAdd (root a))) := by
  apply MonoidHom.ext; intro x
  change t (pull (reflection a) x) = _
  rw [pull_reflection, map_div, map_zpow]
  rfl

theorem prefix_ratio (b : Word m n) (e : Fin n ≃ Upper m)
    (he : ∀ i, act b i.castSucc (coroot (b i).val) = coroot (e i))
    (t : Point (X m)) (j : Fin (n+1)) :
    Fin.partialProd (fun i => evaluate (exponent (e i)) (t (Multiplicative.ofAdd (root (b i).val)))) j =
      t / move (act b j) t := by
  induction j using Fin.induction with
  | zero => simp [move_one]; exact (div_self' t).symm
  | succ i ih =>
    have h (z : ℂˣ) : move (act b i.castSucc) (evaluate (exponent (b i).val) z) =
        evaluate (exponent (e i)) z := by
      change move _ (evaluate (pairing (coroot (b i).val)) z) = _
      rw [move_evaluate, he]; rfl
    have hs : act b i.succ = act b i.castSucc * reflection (b i).val := by
      rw [act, Fin.partialProd_succ]; rfl
    have hm (w : Y m ≃ₗ[ℤ] Y m) (u v : Point (X m)) : move w (u / v) = move w u / move w v := rfl
    rw [Fin.partialProd_succ, ih, hs, move_mul, move_reflection, hm]
    rw [h]
    exact (div_mul_eq_mul_div t (move (act b i.castSucc) t)
      (evaluate (exponent (e i)) (t (Multiplicative.ofAdd (root (b i).val))))).trans
        (div_div_eq_mul_div t _ _).symm

variable [NeZero m]

/-- The action on the character lattice before the change of Cartan. -/
def outer (m : ℕ) [NeZero m] : MulAut (X m) := if Even m then diagram m else 1

def quasi (t : Point (X m)) : Point (X m) where
  toFun x := star (t (outer m x))
  map_one' := by simp
  map_mul' x y := by simp

theorem outer_outer (x : X m) : outer m (outer m x) = x := by
  unfold outer
  split
  · exact congrArg Multiplicative.ofAdd (reflect_reflect x.toAdd)
  rfl

theorem twice_expand (v : Y m) : ∑ i, v.val i • twice i = (2 : ℤ) • v := by
  apply Subtype.ext
  funext j
  simp [Finset.sum_apply, twice_apply, -Fintype.sum_option, mul_comm]

theorem twice_ext (x y : Weight m) (h : ∀ i, x (twice i) = y (twice i)) : x = y := by
  ext v
  have ht : x ((2 : ℤ) • v) = y ((2 : ℤ) • v) := by
    rw [← twice_expand, map_sum, map_sum]
    simp only [map_smul, h]
  simp only [map_smul, smul_eq_mul] at ht
  omega

theorem opposition (hw : RealEllipticWordStatement) (ho : RealEllipticAxesStatement)
    (b : Word m n) (he : remaining (act b (Fin.last n)) = ∅) (x : X m) :
    pull (act b (Fin.last n)) x = (outer m x)⁻¹ := by
  obtain ⟨h,h'⟩ := ho m n b (negative hw b he)
  apply Multiplicative.toAdd.injective
  apply twice_ext
  intro i
  have hi := EllipticAxes.act_vector b (Fin.last n) (.inl i)
  change x.toAdd (act b (Fin.last n) (twice i)) = -(outer m x).toAdd (twice i)
  change act b (Fin.last n) (twice i) = _ at hi
  rw [hi]
  cases i with
  | some i =>
    rw [h]
    unfold outer
    split
    · change x.toAdd (-twice (some i)) = -reflect x.toAdd (twice (some i))
      simp [reflect_apply, twice_apply]
    exact map_neg _ _
  | none =>
    rw [h']
    by_cases hx : Even m
    · rw [ite_eq_right (by simpa using hx : ¬Odd m), outer, ite_eq_left hx]
      change x.toAdd (twice none) = -reflect x.toAdd (twice none)
      rw [reflect_apply, twice_apply, ite_eq_left rfl]
      omega
    rw [ite_eq_left (Nat.not_even_iff_odd.mp hx), outer, ite_eq_right hx]
    exact map_neg _ _

theorem move_quasi (hw : RealEllipticWordStatement) (ho : RealEllipticAxesStatement)
    (b : Word m n) (he : remaining (act b (Fin.last n)) = ∅) (t : Point (X m)) :
    move (act b (Fin.last n)) (quasi t) = sigma t := by
  apply MonoidHom.ext; intro x
  change star (t (outer m (pull (act b (Fin.last n)) x))) = _
  rw [opposition hw ho b he, map_inv, outer_outer, map_inv, star_inv, sigma_apply]

theorem move_fixed (hw : RealEllipticWordStatement) (ho : RealEllipticAxesStatement)
    (b : Word m n) (he : remaining (act b (Fin.last n)) = ∅)
    (t : Point (X m)) (ht : t ∈ fixed (diagram m)) : move (act b (Fin.last n)) t = t⁻¹ := by
  apply MonoidHom.ext; intro x
  change t (pull (act b (Fin.last n)) x) = (t x)⁻¹
  rw [opposition hw ho b he, map_inv, outer]
  split
  · exact congrArg Inv.inv (ht x)
  rfl

theorem scale_product (hw : RealEllipticWordStatement) (ho : RealEllipticAxesStatement)
    (hd : RealEllipticDescentStatement) (b : Word m n) (e : Fin n ≃ Upper m)
    (he : ∀ i, act b i.castSucc (coroot (b i).val) = coroot (e i))
    (hl : remaining (act b (Fin.last n)) = ∅) (c : Upper m → ℂˣ)
    (hc : ∀ a, EllipticWord.height m (coroot a) = 1 → c (swapLast m a) = c a) :
    correction (exponent ∘ e) (fun i => c (b i).val) ∈ fixed (diagram m) := by
  obtain ⟨t,ht,h⟩ := hd m c hc
  have hs (i : Fin n) := h (b i).val (((hw m).2.1 _).mp (b i).property)
  have hp := prefix_ratio b e he t (Fin.last n)
  simp_rw [hs] at hp
  rw [move_fixed hw ho b hl t ht] at hp
  unfold Fin.partialProd at hp
  rw [List.take_of_length_le (by simp), Fin.prod_ofFn] at hp
  change (∏ i, evaluate (exponent (e i)) (c (b i).val)) ∈ fixed (diagram m)
  rw [hp]
  exact (fixed _).div_mem ht ((fixed _).inv_mem ht)

theorem point_product (t : Point (X m)) :
    ∏ i, evaluate (pairing (generator i)) (t (Multiplicative.ofAdd (coordinate i))) = t := by
  apply MonoidHom.ext; intro x
  rw [MonoidHom.finsetProd_apply]
  change ∏ i, t (Multiplicative.ofAdd (coordinate i)) ^ x.toAdd (generator i) = t x
  simp_rw [← map_zpow]
  rw [← map_prod, weight_product]
  rfl

universe u v

variable {G : Type u} {L : Type v} [Group G] [MulAction G L] {ι : Point (X m) →* G} {φ : Wall m → SL →* G}

theorem transport (d : OnTorus ι φ) (b : Word m n) (j : Fin (n+1)) (t : Point (X m)) :
    representative (φ ∘ b) j * ι t = ι (move (act b j) t) * representative (φ ∘ b) j := by
  let g := representative (φ ∘ b) j
  let p (u : Point (X m)) := g * ι u = ι (move (act b j) u) * g
  change p t
  rw [← point_product t]
  apply Finset.prod_induction _ p
  · intro x y hx hy
    unfold p at *
    rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, map_mul, map_mul, mul_assoc]
  · simp [p]
  intro i _
  unfold p
  rw [move_evaluate]
  exact d.transport b j _ _

variable {U V : Subgroup G} {H : Fin (n+1) → L} {Z : L} {S A : MulAut G} {τ : L → L}

omit [NeZero m] in
theorem conjugate_mul (g : G) (x y : Point (X m)) :
    g * ι x * ι y * (g * ι x)⁻¹ = g * ι y * g⁻¹ := by
  have hh : ι x * ι y = ι y * ι x := by rw [← map_mul, mul_comm x y, map_mul]
  rw [mul_assoc g, hh, ← mul_assoc, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

theorem compact (hw : RealEllipticWordStatement) (ho : RealEllipticAxesStatement)
    (d : OnTorus ι φ) (b : Word m n) (hl : remaining (act b (Fin.last n)) = ∅)
    (hs : ∀ t, S (ι t) = ι (quasi t)) (g : G) (z : Point (X m))
    (hg : g⁻¹ * S g = ι z * representative (φ ∘ b) (Fin.last n)) (t : Point (X m)) :
    S (g * ι t * g⁻¹) = g * ι (sigma t) * g⁻¹ := by
  have ht := transport d b (Fin.last n) (quasi t)
  rw [move_quasi hw ho b hl] at ht
  have he : S g = g * ι z * representative (φ ∘ b) (Fin.last n) := by
    rw [mul_assoc, ← hg, mul_inv_cancel_left]
  rw [map_mul, map_mul, map_inv, hs, he, mul_assoc (g * ι z), ht,
    ← mul_assoc, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, conjugate_mul]

omit [NeZero m] in
theorem fixed_normalized (hr : Rational ι U V H Z S τ)
    (F : L → L) (hF : ∀ (g : G) (x : L), F (g • x) = A g • F x)
    (hu : ∀ u ∈ U, A u ∈ U) (hv : ∀ v ∈ V, A v ∈ V)
    (hH : F (H 0) = H 0) (hz : F Z = Z) {g : G}
    (hg : Normalized U V g) (he : g • H 0 = Z) : A g = g := by
  have hAg : Normalized U V (A g) := by
    obtain ⟨u,h₁,v,h₂,rfl⟩ := hg
    exact ⟨_,hu u h₁,_,hv v h₂,map_mul _ _ _⟩
  have h : A g • H 0 = Z := by simpa only [hF, hH, hz] using congrArg F he
  apply Normalized.unique hr.opposite hr.disjoint hAg hg
  apply hr.regular
  rw [mul_smul, he, ← h, inv_smul_smul]

omit [NeZero m] in
theorem compact_of_real_conjugate (hr : Rational ι U V H Z S τ)
    {g : G} (he : g • H 0 = Z) (hc : ∀ t, S (g * ι t * g⁻¹) = g * ι (sigma t) * g⁻¹)
    (q h : G) (hq : S q = q) (hh : h • H 0 = q • Z) (t : Point (X m)) :
    S (h * ι t * h⁻¹) = h * ι (sigma t) * h⁻¹ := by
  have ht : (q*g)⁻¹ * h ∈ ι.range := by
    apply hr.regular
    rw [mul_smul, hh, ← he, ← mul_smul q g, inv_smul_smul]
  obtain ⟨x,hx⟩ := ht
  rw [show h = q * g * ι x by rw [hx, mul_inv_cancel_left], conjugate_mul, conjugate_mul]
  have hy (u : Point (X m)) : q * g * ι u * (q * g)⁻¹ = q * (g * ι u * g⁻¹) * q⁻¹ := by group
  rw [hy, hy, map_mul, map_mul S q, hc, map_inv, hq]

theorem fixed_lift (hθ : ∀ t, A (ι t) = ι (t.comp (diagram m).toMonoidHom))
    (hc : Function.Commute A S) {g w : G} (hg : A g = g) {z : Point (X m)}
    (hz : z ∈ fixed (diagram m)) (he : g⁻¹ * S g = ι z * w) : A w = w := by
  have ht : z.comp (diagram m).toMonoidHom = z := MonoidHom.ext hz
  have h := congrArg A he
  rw [map_mul, map_inv, hc g, hg, he, map_mul A, hθ, ht] at h
  exact (mul_left_cancel h).symm

/-- Descent from the quasi-split pinning and a normalized diagonalizer. -/
theorem twisted (hk : RealEllipticKostantStatement.{u,v,0}) (hw : RealEllipticWordStatement)
    (ho : RealEllipticAxesStatement) (hd : RealEllipticDescentStatement)
    (d : OnTorus ι φ) (b : Word m n) (e : Fin n ≃ Upper m)
    (he : ∀ i, act b i.castSucc (coroot (b i).val) = coroot (e i))
    (hl : remaining (act b (Fin.last n)) = ∅)
    {k : Fin m → ℝ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (c : Upper m → ℂˣ) (hsc : ∀ a, EllipticWord.height m (coroot a) = 1 → c (swapLast m a) = c a)
    (hpos : ∀ a, EllipticWord.height m (coroot a) = 1 → ∃ r : ℝ, 0 < r ∧ (c a : ℂ) = r)
    (co : Coordinates U V (φ ∘ b) H Z (data ha hp ∘ e) (fun i => c (b i).val))
    (hr : Rational ι U V H Z S τ) (hg : ∃ g : G, Normalized U V g ∧ g • H 0 = Z)
    (q h : G) (hreal : S q = q) (hz : h • H 0 = q • Z) (hs : ∀ t, S (ι t) = ι (quasi t))
    (hi : Function.Injective ι) (hθ : ∀ t, A (ι t) = ι (t.comp (diagram m).toMonoidHom))
    (hc : Function.Commute A S) (hh : A h = h)
    (F : L → L) (hF : ∀ (g : G) (x : L), F (g • x) = A g • F x)
    (hu : ∀ u ∈ U, A u ∈ U) (hv : ∀ v ∈ V, A v ∈ V)
    (hH : F (H 0) = H 0) (hZ : F Z = Z) :
    ∃ u : cycles (diagram m), transported ι S h (representative (φ ∘ b) (Fin.last n))
      (correction exponent (fun _ => phase)) = ι u.val ∧ classOf (diagram m) u = 1 := by
  obtain ⟨g,hg,hg'⟩ := hg
  have heq := cocycle co (d.coroots b e he) hr g hg hg'
  have hσ := compact_of_real_conjugate hr hg' (compact hw ho d b hl hs g _ heq) q h hreal hz
  have hfix := fixed_normalized hr F hF hu hv hH hZ hg hg'
  have ht := scale_product hw ho hd b e he hl c hsc
  have ha' := (correction_data ha hp).1
  rw [← correction_order e] at ha'
  rw [map_mul (correction (exponent ∘ e))] at heq
  have hw' := fixed_lift hθ hc hfix ((fixed _).mul_mem ht ha') heq
  exact EllipticWord.twisted hk d b e he ha hp co hr ⟨g,hg,hg'⟩ q h hreal hz hσ hi A hθ hc hh hw'
    (fun i => hpos _ (((hw m).2.1 _).mp (b i).property))

end EllipticDescent

end Langlands.Endoscopy.Real
