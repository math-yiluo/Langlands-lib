import Langlands.Stabilization.Descent.DescentFixed

/-! # Components, chamber transport and the twisted Galois action -/

namespace Langlands.Stabilization.Descent

open Field StableParameters Endoscopy.TwistedConjugacy

namespace DescentFixed

variable {F : Type} [Field F] {A : Coordinates F} {H : Chambers A} {p : Pair A}

private lemma carries_mul {w v : A.W} {m n r : A.Mu} (hw : H.Carries w n r)
    (hv : H.Carries v m n) : H.Carries (w * v) m r := by
  constructor
  · rw [map_mul, Equiv.Perm.mul_apply, hv.1, hw.1]
  · rw [map_mul, show ⇑(H.weyl w * H.weyl v) = H.weyl w ∘ H.weyl v from rfl,
      Set.image_comp, hv.2, hw.2]

private lemma carries_inv {w : A.W} {m n : A.Mu} (hw : H.Carries w m n) :
    H.Carries w⁻¹ n m := by
  constructor
  · rw [← hw.1, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  · rw [← hw.2, Set.image_image]
    simp [← Equiv.Perm.mul_apply]

private lemma carries_gal {w : A.W} {m : A.Mu} (hw : H.Carries w m m)
    (σ : absoluteGaloisGroup F) : H.Carries (A.gal σ w) (A.base σ m) (A.base σ m) := by
  constructor
  · rw [← A.compatible, hw.1]
  · rw [← H.based σ m, Set.image_image]
    simp_rw [← H.compatible]
    rw [← Set.image_image, hw.2]

private lemma carries_twist (hp : H.Normalized p) {w : A.W} (hw : H.Carries w p.mu p.mu)
    (σ : absoluteGaloisGroup F) : H.Carries (twist p σ w) p.mu p.mu :=
  carries_mul (carries_mul (hp σ) (carries_gal hw σ)) (carries_inv (hp σ))

private lemma central_unique {w : A.W} {m : A.Mu} (h : H.Carries w m m)
    (hw : w ∈ A.central m) : w = 1 := by
  have he : (⟨w, hw⟩ : A.central m) = 1 := (H.adjust m 1).unique
    (by simpa using h.2) (by simp)
  exact congrArg Subtype.val he

variable {I G : Type} [Group I] [Group G]
  [MulDistribMulAction (absoluteGaloisGroup F) I] [MulDistribMulAction (absoluteGaloisGroup F) G]
  {D : DescentInclusion (absoluteGaloisGroup F) I G} {C : DescentComponents D}
  (L : Diagram H p C)

private lemma agree (x y : L.B) (hx : H.Carries (L.b x) p.mu p.mu)
    (hy : H.Carries (L.b y) p.mu p.mu) : C.π x.val = C.π y.val ↔ L.b x = L.b y := by
  constructor
  · intro e
    have hc := L.connected (x * y⁻¹) (by simp [e])
    rw [map_mul, map_inv] at hc
    exact mul_inv_eq_one.mp (central_unique (carries_mul hx (carries_inv hy)) hc)
  · intro e
    have hc := L.kernel (x * y⁻¹) (by simp [e])
    simpa [mul_inv_eq_one] using hc

private lemma realize (w : A.W) (hw : H.Carries w p.mu p.mu) : ∃ z : L.B, L.b z = w := by
  let _ := L.action
  obtain ⟨x, hx, a, ha⟩ := L.lift w hw
  let y := (L.t a)⁻¹ * x
  have hs : y.val ∈ C.i.range := by
    rw [L.centralizer, MulAction.mem_stabilizer_iff]
    change ((L.t a).val⁻¹ * x.val) • L.point = L.point
    rw [mul_smul, ha, inv_smul_smul]
  obtain ⟨z, hz⟩ := hs
  have hb : z ∈ L.B := by
    rw [L.normalizer, Subgroup.mem_comap, hz]
    exact y.property
  refine ⟨⟨z, hb⟩, (L.chart _ y hz).trans ?_⟩
  unfold y
  rw [map_mul, map_inv, L.torus, hx, inv_one, one_mul]

private lemma embedding (hp : H.Normalized p) :
    ∃ e : C.Q →* A.W, Function.Injective e ∧ Set.range e = {w | H.Carries w p.mu p.mu} ∧
      (∀ z : L.B, H.Carries (L.b z) p.mu p.mu → e (C.π z.val) = L.b z) ∧
      ∀ (σ : absoluteGaloisGroup F) q, e (σ • q) = twist p σ (e q) := by
  choose s hs hb using L.based
  have eq (q : C.Q) (z : L.B) (hz : H.Carries (L.b z) p.mu p.mu) (h : C.π z.val = q) :
      L.b (s q) = L.b z := (agree L _ _ (hb q) hz).mp ((hs q).trans h.symm)
  let e : C.Q →* A.W := {
    toFun := fun q => L.b (s q)
    map_one' := (eq 1 1 (by simp [Chambers.Carries]) (by simp)).trans (map_one _)
    map_mul' := fun q r => (eq _ (s q * s r) (by rw [map_mul]; exact carries_mul (hb q) (hb r))
      (by simp [hs])).trans (map_mul _ _ _) }
  refine ⟨e, ?_, ?_, fun z hz => eq _ z hz rfl, ?_⟩
  · intro q r he
    exact (hs q).symm.trans (((agree L _ _ (hb q) (hb r)).mpr he).trans (hs r))
  · ext w
    constructor
    · rintro ⟨q, rfl⟩
      exact hb q
    · intro hw
      obtain ⟨z, rfl⟩ := realize L w hw
      exact ⟨_, eq _ z hw rfl⟩
  · intro σ q
    obtain ⟨y, hy, ht⟩ := L.transport σ (s q) (hb q)
    rw [hs] at hy
    exact (eq _ y (ht.symm ▸ carries_twist hp (hb q) σ) hy).trans ht

end DescentFixed

open DescentFixed

theorem descentFixed : DescentFixedStatement := by
  intro hc F _ A H p hp I G _ _ _ _ D C L
  obtain ⟨e, hi, hr, hv, he⟩ := embedding L hp
  have hf (q : C.Q) : q ∈ fixedGroup (absoluteGaloisGroup F) C.Q ↔ Intertwines (e q) p p := by
    apply forall_congr'
    intro σ
    rw [← hi.eq_iff, he, DescentFixed.twist, mul_inv_eq_iff_eq_mul, eq_comm]
  let f : fixedGroup (absoluteGaloisGroup F) C.Q → H.fix p := fun q =>
    ⟨e q.val, (Set.ext_iff.mp hr _).mp (Set.mem_range_self q.val), (hf q.val).mp q.property⟩
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)), ?_⟩
    rintro ⟨w, hw, ht⟩
    obtain ⟨q, rfl⟩ := (Set.ext_iff.mp hr w).mpr hw
    exact ⟨⟨q, (hf q).mpr ht⟩, rfl⟩
  let a := Equiv.ofBijective f hb
  exact ⟨⟨e, hi, hr, hv, he⟩, ⟨a⟩, (hc D C).2.2.2.2.trans (Nat.card_congr a)⟩

end Langlands.Stabilization.Descent
