import Langlands.Cohomology.HomogeneousCochainFunctions
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Vanishing of `𝔽_p`-cochain cohomology by Artin–Schreier descent

An algebraic form of Serre's argument for the vanishing of `H^q(π, 𝔽_p)`, `q ≥ 2`, for the
fundamental group of an affine scheme of characteristic `p`.
-/

namespace Langlands.HomogeneousCochain

open Function

variable {π : Type*} [Group π]

section Cone

variable {G : Type*} [Group G] [Fintype G] {R : Type*} [Ring R] [MulSemiringAction G R]

/-- The action of `π` on `R` through `q : π →* G`, as additive maps. -/
def actionVia (q : π →* G) (R : Type*) [Ring R] [MulSemiringAction G R] (g : π) : R →+ R :=
  DistribSMul.toAddMonoidHom R (q g)

omit [Fintype G] in
@[simp]
theorem actionVia_apply (q : π →* G) (g : π) (b : R) : actionVia q R g b = q g • b :=
  rfl

theorem cons_mul_cons {n : ℕ} (a b : π) (x y : Fin n → π) :
    (fun i => (Fin.cons a x : Fin (n + 1) → π) i * (Fin.cons b y : Fin (n + 1) → π) i) =
      Fin.cons (a * b) (fun i => x i * y i) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem mul_cons {n : ℕ} (g a : π) (x : Fin n → π) :
    (fun i => g * (Fin.cons a x : Fin (n + 1) → π) i) = Fin.cons (g * a) (fun i => g * x i) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The cone over a section of `q`, with coefficients the translates of `t`, preserves
equivariance and right invariance under the kernel of `q`. -/
theorem cone_isEquivariant_isRightInvariant {q : π →* G} (hq : Surjective q) (t : R) {n : ℕ}
    {F : (Fin (n + 2) → π) → R} (hFe : IsEquivariant (actionVia q R) F)
    (hFr : IsRightInvariant (q.ker : Set π) F) :
    IsEquivariant (actionVia q R) (cone (fun γ : G => γ • t) (surjInv hq) F) ∧
      IsRightInvariant (q.ker : Set π) (cone (fun γ : G => γ • t) (surjInv hq) F) := by
  constructor
  · intro g x
    simp only [cone, actionVia_apply, Finset.smul_sum, smul_mul']
    refine (Fintype.sum_equiv (Equiv.mulLeft (q g)) _ _ fun γ => ?_).symm
    simp only [Equiv.coe_mulLeft, mul_smul]
    congr 1
    rw [← actionVia_apply q, ← hFe, mul_cons]
    have hu : (g * surjInv hq γ)⁻¹ * surjInv hq (q g * γ) ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, surjInv_eq hq, surjInv_eq hq,
        mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
    have h := hFr (Fin.cons (g * surjInv hq γ) fun i => g * x i)
      (Fin.cons ((g * surjInv hq γ)⁻¹ * surjInv hq (q g * γ)) fun _ => 1)
      (fun i => Fin.cases hu (fun _ => q.ker.one_mem) i)
    rw [← h, cons_mul_cons]
    simp [mul_assoc]
  · intro x y hy
    simp only [cone]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have h := hFr (Fin.cons (surjInv hq γ) x) (Fin.cons 1 y)
      (fun i => Fin.cases q.ker.one_mem (fun i => hy i) i)
    rw [cons_mul_cons, mul_one] at h
    rw [h]

/-- **Descent at a finite level.** If `∑ γ, γ • t = 1`, every equivariant, right
`ker q`-invariant cocycle of positive degree with values in `R` is the differential of an
equivariant, right `ker q`-invariant cochain. -/
theorem exists_d_eq_of_sum_smul_eq_one {q : π →* G} (hq : Surjective q) {t : R}
    (ht : ∑ γ : G, γ • t = 1) {n : ℕ} {F : (Fin (n + 2) → π) → R}
    (hFe : IsEquivariant (actionVia q R) F) (hFr : IsRightInvariant (q.ker : Set π) F)
    (hFd : d (n + 1) F = 0) :
    ∃ E : (Fin (n + 1) → π) → R, IsEquivariant (actionVia q R) E ∧
      IsRightInvariant (q.ker : Set π) E ∧ d n E = F :=
  ⟨_, (cone_isEquivariant_isRightInvariant hq t hFe hFr).1,
    (cone_isEquivariant_isRightInvariant hq t hFe hFr).2, d_cone_of_d_eq_zero ht _ hFd⟩

/-- A right `ker q`-invariant cochain has finite range when `q` is surjective onto a finite
group. -/
theorem finite_range_of_isRightInvariant {q : π →* G} (hq : Surjective q) {M : Type*}
    [AddCommGroup M] {m : ℕ} {E : (Fin m → π) → M} (hE : IsRightInvariant (q.ker : Set π) E) :
    (Set.range E).Finite := by
  refine (Set.finite_range fun y : Fin m → G => E fun i => surjInv hq (y i)).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨fun i => q (x i), ?_⟩
  have h := hE x (fun i => (x i)⁻¹ * surjInv hq (q (x i))) fun i => by
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, surjInv_eq hq, inv_mul_cancel]
  simpa using h

end Cone

section ArtinSchreier

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The Artin–Schreier map `b ↦ b ^ p - b` of a commutative ring of characteristic `p`, as an
additive map. -/
def artinSchreier : R →+ R where
  toFun b := b ^ p - b
  map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_add' a b := by simp only [add_pow_char]; ring

variable {R p}

theorem artinSchreier_apply (b : R) : artinSchreier R p b = b ^ p - b :=
  rfl

theorem artinSchreier_castHom (a : ZMod p) :
    artinSchreier R p (ZMod.castHom (dvd_refl p) R a) = 0 := by
  rw [artinSchreier_apply, ← map_pow, ZMod.pow_card, sub_self]

theorem map_artinSchreier {S : Type*} [CommRing S] [CharP S p] (f : R →+* S) (b : R) :
    f (artinSchreier R p b) = artinSchreier S p (f b) := by
  simp [artinSchreier_apply]

theorem smul_artinSchreier {G : Type*} [Monoid G] [MulSemiringAction G R] (g : G) (b : R) :
    g • artinSchreier R p b = artinSchreier R p (g • b) := by
  simp [artinSchreier_apply, smul_sub]

omit [Fact p.Prime] in
/-- A ring action fixes the image of `ZMod p`. -/
theorem smul_castHom {G : Type*} [Monoid G] [MulSemiringAction G R] (g : G) (a : ZMod p) :
    g • ZMod.castHom (dvd_refl p) R a = ZMod.castHom (dvd_refl p) R a :=
  RingHom.congr_fun (RingHom.ext_zmod
    ((MulSemiringAction.toRingHom G R g).comp (ZMod.castHom (dvd_refl p) R)) _) a

end ArtinSchreier

/-- A ring homomorphism commutes with the deletion differential. -/
theorem d_ringHom_comp {X R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ)
    (F : (Fin (n + 1) → X) → R) : (fun x => f (d n F x)) = d n (fun y => f (F y)) :=
  d_comp f.toAddMonoidHom n F

section Descent

variable {p : ℕ} {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {q : ∀ i, π →* G i}
  {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, MulSemiringAction (G i) (B i)]

/-- Artin–Schreier roots for finitely many elements at once: if every element of every level
acquires a root of `X ^ p - X - b` at a further level, then so does every finite set. -/
theorem exists_roots_finset
    (hroot : ∀ i (b : B i), ∃ j, (q j).ker ≤ (q i).ker ∧ ∃ f : B i →+* B j,
      (∀ g b', f (q i g • b') = q j g • f b') ∧ ∃ r : B j, r ^ p - r = f b)
    (i : ι) (S : Finset (B i)) :
    ∃ j, (q j).ker ≤ (q i).ker ∧ ∃ f : B i →+* B j, (∀ g b', f (q i g • b') = q j g • f b') ∧
      ∀ b ∈ S, ∃ r : B j, r ^ p - r = f b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨i, le_rfl, RingHom.id _, fun _ _ => rfl, by simp⟩
  | insert b S _ ih =>
    obtain ⟨j, hj, f, hf, hS⟩ := ih
    obtain ⟨k, hk, f', hf', r, hr⟩ := hroot j (f b)
    refine ⟨k, hk.trans hj, f'.comp f, fun g b' => by simp [hf, hf'], fun b' hb' => ?_⟩
    rcases Finset.mem_insert.1 hb' with rfl | hb'
    · exact ⟨r, hr⟩
    · obtain ⟨r', hr'⟩ := hS b' hb'
      exact ⟨f' r', by rw [← map_pow, ← map_sub, hr', RingHom.comp_apply]⟩

variable [Fact p.Prime] [∀ i, Fintype (G i)] [∀ i, CharP (B i) p]

/-- **Vanishing of `𝔽_p`-cochain cohomology by Artin–Schreier descent.** Suppose given finite
quotients `q i : π → G i` and rings `B i` of characteristic `p` with an action of `G i` such
that: some `t` has `∑ γ, γ • t = 1`; the solutions of `b ^ p = b` lie in `ZMod p`; and every
element `b` of a level becomes of the form `r ^ p - r` at a further level. Then every invariant
`ZMod p`-valued homogeneous cocycle of degree `n + 2` which is right invariant under some
`ker q i` is the differential of an invariant cochain which is right invariant under some
`ker q j`. -/
theorem exists_d_eq_of_artinSchreier (hq : ∀ i, Surjective (q i))
    (htrace : ∀ i, ∃ t : B i, ∑ γ : G i, γ • t = 1)
    (hfix : ∀ i (b : B i), b ^ p = b → ∃ a : ZMod p, ZMod.castHom (dvd_refl p) (B i) a = b)
    (hroot : ∀ i (b : B i), ∃ j, (q j).ker ≤ (q i).ker ∧ ∃ f : B i →+* B j,
      (∀ g b', f (q i g • b') = q j g • f b') ∧ ∃ r : B j, r ^ p - r = f b)
    {n : ℕ} (i : ι) {F : (Fin (n + 3) → π) → ZMod p}
    (hFe : ∀ (g : π) x, F (fun k => g * x k) = F x)
    (hFr : IsRightInvariant ((q i).ker : Set π) F) (hFd : d (n + 2) F = 0) :
    ∃ j, ∃ E : (Fin (n + 2) → π) → ZMod p, (∀ (g : π) x, E (fun k => g * x k) = E x) ∧
      IsRightInvariant ((q j).ker : Set π) E ∧ d (n + 1) E = F := by
  classical
  -- the cocycle with values in `B i`
  have hF₁e : IsEquivariant (actionVia (q i) (B i))
      (fun x => ZMod.castHom (dvd_refl p) (B i) (F x)) := fun g x => by
    simp only [actionVia_apply, smul_castHom, hFe]
  have hF₁r : IsRightInvariant ((q i).ker : Set π)
      (fun x => ZMod.castHom (dvd_refl p) (B i) (F x)) := fun x y hy => by
    simp only [hFr x y hy]
  have hF₁d : d (n + 2) (fun x => ZMod.castHom (dvd_refl p) (B i) (F x)) = 0 := by
    rw [← d_ringHom_comp, hFd]
    funext x
    simp
  -- it is a coboundary over `B i`
  obtain ⟨t, ht⟩ := htrace i
  obtain ⟨E₁, hE₁e, hE₁r, hE₁d⟩ := exists_d_eq_of_sum_smul_eq_one (hq i) ht hF₁e hF₁r hF₁d
  -- the Artin–Schreier image of `E₁` is a cocycle, hence a coboundary
  have hPe : IsEquivariant (actionVia (q i) (B i)) (fun x => artinSchreier (B i) p (E₁ x)) :=
    fun g x => by
      simp only [hE₁e g x, actionVia_apply, smul_artinSchreier]
  have hPr : IsRightInvariant ((q i).ker : Set π) (fun x => artinSchreier (B i) p (E₁ x)) :=
    fun x y hy => by simp only [hE₁r x y hy]
  have hPd : d (n + 1) (fun x => artinSchreier (B i) p (E₁ x)) = 0 := by
    rw [← d_comp, hE₁d]
    funext x
    exact artinSchreier_castHom _
  obtain ⟨D, hDe, hDr, hDd⟩ := exists_d_eq_of_sum_smul_eq_one (hq i) ht hPe hPr hPd
  -- the finitely many values of `D` acquire Artin–Schreier roots at a further level
  have hfin := finite_range_of_isRightInvariant (hq i) hDr
  obtain ⟨j, hji, f, hf, hroots⟩ := exists_roots_finset hroot i hfin.toFinset
  choose! ρ hρ using hroots
  have hρD : ∀ x, artinSchreier (B j) p (ρ (D x)) = f (D x) := fun x =>
    hρ _ (hfin.mem_toFinset.2 (Set.mem_range_self x))
  -- an equivariant cochain `D'` with `℘ ∘ D' = f ∘ D`
  set D' : (Fin (n + 1) → π) → B j := fun x => q j (x 0) • ρ (D fun k => (x 0)⁻¹ * x k)
    with hD'
  have hD'AS : ∀ x, artinSchreier (B j) p (D' x) = f (D x) := by
    intro x
    rw [hD', ← smul_artinSchreier, hρD, ← hf, ← actionVia_apply (q i), ← hDe]
    simp
  have hD'e : IsEquivariant (actionVia (q j) (B j)) D' := fun g x => by
    simp only [hD', actionVia_apply, map_mul, mul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
  have hD'r : IsRightInvariant ((q j).ker : Set π) D' := fun x y hy => by
    have hy0 : q j (y 0) = 1 := hy 0
    have hyi : ∀ k, y k ∈ (q i).ker := fun k => hji (hy k)
    simp only [hD', map_mul, hy0, mul_one]
    congr 2
    have h1 := hDe (y 0)⁻¹ (fun k => (x 0)⁻¹ * x k * y k)
    have h2 := hDr (fun k => (x 0)⁻¹ * x k) y hyi
    rw [actionVia_apply, map_inv, (MonoidHom.mem_ker).1 (hyi 0), inv_one, one_smul, h2] at h1
    rw [← h1]
    simp only [mul_inv_rev, mul_assoc]
  -- the corrected cochain `E₂` has values fixed by Frobenius
  set E₂ : (Fin (n + 2) → π) → B j := fun x => f (E₁ x) - d n D' x with hE₂
  have hE₂AS : ∀ x, artinSchreier (B j) p (E₂ x) = 0 := by
    intro x
    have h1 : artinSchreier (B j) p (d n D' x) = f (d n D x) := by
      rw [congrFun (d_comp (artinSchreier (B j) p) n D') x, congrFun (d_ringHom_comp f n D) x]
      simp only [hD'AS]
    rw [hE₂, map_sub, h1, ← map_artinSchreier, hDd, sub_self]
  have hE₂d : d (n + 1) E₂ = fun x => ZMod.castHom (dvd_refl p) (B j) (F x) := by
    rw [show E₂ = (fun x => f (E₁ x)) - d n D' from rfl, map_sub, d_d, sub_zero,
      ← d_ringHom_comp, hE₁d]
    funext x
    exact RingHom.congr_fun (RingHom.ext_zmod (f.comp (ZMod.castHom (dvd_refl p) (B i))) _) (F x)
  have hE₂e : IsEquivariant (actionVia (q j) (B j)) E₂ := fun g x => by
    simp only [hE₂, actionVia_apply, smul_sub]
    rw [hE₁e, actionVia_apply, hf, isEquivariant_d hD'e g x, actionVia_apply]
  have hE₂r : IsRightInvariant ((q j).ker : Set π) E₂ := fun x y hy => by
    simp only [hE₂]
    rw [hE₁r x y (fun k => hji (hy k)), isRightInvariant_d hD'r x y hy]
  -- descend `E₂` to `ZMod p`
  have hfix' : ∀ x, ∃ a : ZMod p, ZMod.castHom (dvd_refl p) (B j) a = E₂ x := fun x =>
    hfix j _ (sub_eq_zero.1 (hE₂AS x))
  choose E hE using hfix'
  have hinj := ZMod.castHom_injective (n := p) (B j)
  refine ⟨j, E, fun g x => hinj ?_, fun x y hy => hinj ?_, funext fun x => hinj ?_⟩
  · rw [hE, hE, hE₂e, actionVia_apply, ← hE x, smul_castHom]
  · rw [hE, hE, hE₂r x y hy]
  · rw [congrFun (d_ringHom_comp (ZMod.castHom (dvd_refl p) (B j)) (n + 1) E) x,
      show (fun y => ZMod.castHom (dvd_refl p) (B j) (E y)) = E₂ from funext hE, hE₂d]

end Descent

end Langlands.HomogeneousCochain
