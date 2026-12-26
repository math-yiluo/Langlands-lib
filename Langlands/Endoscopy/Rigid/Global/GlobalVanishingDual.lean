import Langlands.Endoscopy.Rigid.Global.GlobalFreeCharacters
import Langlands.Endoscopy.Rigid.Global.CoinducedCocycle
import Langlands.Endoscopy.Rigid.Global.Band

/-! # Duals of the free coordinates

`Dual F A` is the group of characters of an abelian group `A` with values in `F̄ˣ`, with the
Galois action `(σ x)(a) = σ(x(σ⁻¹ a))` when `A` is a Galois module. For the free coordinates
`free v₀ i` this dual is coinduced from `i.level.subgroup`: the projection `dualAtOne`
restricting a character to the coordinates at the trivial coset satisfies the hypothesis of
`exists_coboundary_of_coinduced`. The file also provides `pull`, the dual of a homomorphism
into the character group, and the elements `pairPart` supported on one pair `{θ, θ c}` at one
infinite place, used to show that a coboundary is trivial on the kernel of `balance`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois

universe u

section Dual

variable (F : Type u) [Field F] (A : Type*) [AddCommGroup A]

/-- Characters of an abelian group with values in `F̄ˣ`. -/
def Dual := Multiplicative A →* (AlgebraicClosure F)ˣ

instance : CommGroup (Dual F A) :=
  inferInstanceAs (CommGroup (Multiplicative A →* (AlgebraicClosure F)ˣ))

variable {F A}

namespace Dual

/-- Evaluation of a character. -/
def eval (x : Dual F A) (a : A) : (AlgebraicClosure F)ˣ :=
  (show Multiplicative A →* (AlgebraicClosure F)ˣ from x) (.ofAdd a)

theorem eval_add (x : Dual F A) (a b : A) : x.eval (a + b) = x.eval a * x.eval b :=
  map_mul (show Multiplicative A →* (AlgebraicClosure F)ˣ from x) (.ofAdd a) (.ofAdd b)

theorem eval_zero (x : Dual F A) : x.eval 0 = 1 :=
  map_one (show Multiplicative A →* (AlgebraicClosure F)ˣ from x)

theorem eval_nsmul (x : Dual F A) (n : ℕ) (a : A) : x.eval (n • a) = x.eval a ^ n :=
  map_pow (show Multiplicative A →* (AlgebraicClosure F)ˣ from x) (.ofAdd a) n

theorem eval_sum {κ : Type*} (x : Dual F A) (s : Finset κ) (f : κ → A) :
    x.eval (∑ k ∈ s, f k) = ∏ k ∈ s, x.eval (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, eval_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, eval_add, ih]

@[simp] theorem mul_eval (x y : Dual F A) (a : A) : (x * y).eval a = x.eval a * y.eval a := rfl

@[simp] theorem inv_eval (x : Dual F A) (a : A) : (x⁻¹).eval a = (x.eval a)⁻¹ := rfl

@[simp] theorem one_eval (a : A) : (1 : Dual F A).eval a = 1 := rfl

theorem prod_eval {κ : Type*} (s : Finset κ) (f : κ → Dual F A) (a : A) :
    (∏ k ∈ s, f k).eval a = ∏ k ∈ s, (f k).eval a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih => rw [Finset.prod_insert hk, Finset.prod_insert hk, mul_eval, ih]

@[ext] theorem ext {x y : Dual F A} (h : ∀ a, x.eval a = y.eval a) : x = y :=
  MonoidHom.ext fun a => h a.toAdd

/-- Construct a character from its values. -/
def ofEval (f : A → (AlgebraicClosure F)ˣ) (h₀ : f 0 = 1) (h : ∀ a b, f (a + b) = f a * f b) :
    Dual F A :=
  show Multiplicative A →* (AlgebraicClosure F)ˣ from
    { toFun := fun a => f a.toAdd
      map_one' := h₀
      map_mul' := fun a b => h a.toAdd b.toAdd }

@[simp] theorem ofEval_eval (f : A → (AlgebraicClosure F)ˣ) (h₀ : f 0 = 1)
    (h : ∀ a b, f (a + b) = f a * f b) (a : A) : (ofEval f h₀ h).eval a = f a := rfl

/-- The dual of a homomorphism. -/
def comap {B : Type*} [AddCommGroup B] (f : A →+ B) : Dual F B →* Dual F A where
  toFun x := ofEval (fun a => x.eval (f a)) (by rw [map_zero, eval_zero])
    (fun a b => by rw [map_add, eval_add])
  map_one' := rfl
  map_mul' _ _ := rfl

theorem comap_eval {B : Type*} [AddCommGroup B] (f : A →+ B) (x : Dual F B) (a : A) :
    (comap f x).eval a = x.eval (f a) := rfl

variable [DistribMulAction Gal(AlgebraicClosure F/F) A]

instance : MulDistribMulAction Gal(AlgebraicClosure F/F) (Dual F A) where
  smul σ x := ofEval (fun a => σ • x.eval (σ⁻¹ • a))
    (by rw [smul_zero, eval_zero, smul_one])
    (fun a b => by rw [smul_add, eval_add, smul_mul'])
  one_smul x := by
    ext a : 1
    change (1 : Gal(AlgebraicClosure F/F)) • x.eval ((1 : Gal(AlgebraicClosure F/F))⁻¹ • a) = _
    rw [inv_one, one_smul, one_smul]
  mul_smul σ τ x := by
    ext a : 1
    change (σ * τ) • x.eval ((σ * τ)⁻¹ • a) = σ • τ • x.eval (τ⁻¹ • σ⁻¹ • a)
    rw [mul_smul, mul_inv_rev, mul_smul]
  smul_mul σ x y := by
    ext a : 1
    exact smul_mul' σ (x.eval (σ⁻¹ • a)) (y.eval (σ⁻¹ • a))
  smul_one σ := by
    ext a : 1
    exact smul_one σ

theorem smul_eval (σ : Gal(AlgebraicClosure F/F)) (x : Dual F A) (a : A) :
    (σ • x).eval a = σ • x.eval (σ⁻¹ • a) := rfl

end Dual

end Dual

section Pull

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  {A : Type*} [AddCommGroup A] [DistribMulAction Gal(AlgebraicClosure F/F) A] {j : Index F}

/-- Points of a finite level, viewed as characters of `A` through `Θ : A → M`. -/
def pull (Θ : A →+ M ι j) : LevelPoints ι j (AlgebraicClosure F) →* Dual F A where
  toFun x := Dual.ofEval (fun a => x.eval (Θ a)) (by rw [map_zero, LevelPoints.eval_zero])
    (fun a b => by rw [map_add, LevelPoints.eval_add])
  map_one' := rfl
  map_mul' _ _ := rfl

omit [DistribMulAction Gal(AlgebraicClosure F/F) A] in
theorem pull_eval (Θ : A →+ M ι j) (x : LevelPoints ι j (AlgebraicClosure F)) (a : A) :
    (pull Θ x).eval a = x.eval (Θ a) := rfl

theorem pull_smul (Θ : A →+ M ι j) (hΘ : ∀ (σ : Gal(AlgebraicClosure F/F)) a, Θ (σ • a) = σ • Θ a)
    (σ : Gal(AlgebraicClosure F/F)) (x : LevelPoints ι j (AlgebraicClosure F)) :
    pull Θ (σ • x) = σ • pull Θ x := by
  ext a : 1
  rw [pull_eval, LevelPoints.smul_eval, Dual.smul_eval, pull_eval, hΘ]

end Pull

section Cocycle

variable {G X : Type*} [Group G] [CommGroup X] [MulDistribMulAction G X]

theorem cocycle_one {z : G → X} (hz : ∀ σ τ, z (σ * τ) = z σ * σ • z τ) : z 1 = 1 := by
  have h := hz 1 1
  rw [one_mul, one_smul] at h
  exact left_eq_mul.mp h

theorem cocycle_mul_of_mem {U : Subgroup G} (hU : ∀ u ∈ U, ∀ x : X, u • x = x) {z : G → X}
    (hz : ∀ σ τ, z (σ * τ) = z σ * σ • z τ) {u : G} (hu : u ∈ U) (σ : G) :
    z (u * σ) = z u * z σ := by
  rw [hz, hU u hu]

theorem cocycle_conj {U : Subgroup G} [U.Normal] (hU : ∀ u ∈ U, ∀ x : X, u • x = x) {z : G → X}
    (hz : ∀ σ τ, z (σ * τ) = z σ * σ • z τ) (t : G) {d : G} (hd : d ∈ U) :
    z (t * d * t⁻¹) = t • z d := by
  have h1 : t * d = (t * d * t⁻¹) * t := by group
  have hconj : t * d * t⁻¹ ∈ U := Subgroup.Normal.conj_mem inferInstance d hd t
  have h2 : z (t * t⁻¹) = z t * t • z t⁻¹ := hz t t⁻¹
  rw [mul_inv_cancel, cocycle_one hz] at h2
  rw [hz, hz, h1, mul_smul, hU _ hconj, mul_right_comm, ← h2, one_mul]

end Cocycle

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  {v₀ : HeightOneSpectrum (𝓞 F)} {i : Index F}

section Coinduced

omit [NumberField F] in
theorem smul_one_quot {G : Type*} [Group G] {U : Subgroup G} [U.Normal] (g : G) :
    g • (1 : G ⧸ U) = (g : G ⧸ U) := by
  rw [smul_quot_eq_mul, mul_one]

open Classical in
theorem restrictAt_mem (θ₀ : i.level.Quot) (ψ : free v₀ i) :
    (fun v θ => if θ = θ₀ then ψ.val v θ else 0) ∈ free v₀ i := by
  refine ⟨fun v hv θ => ?_, fun v θ => ?_⟩
  · simp only [ψ.property.1 v hv θ, ite_self]
  · change (i.level.order : ℕ) • (if θ = θ₀ then ψ.val v θ else 0) = 0
    split_ifs
    · exact ψ.property.2 v θ
    · exact smul_zero _

variable (v₀) in
open Classical in
/-- The coordinates at one coset. -/
def restrictAt (θ₀ : i.level.Quot) : free v₀ i →+ free v₀ i where
  toFun ψ := ⟨_, restrictAt_mem θ₀ ψ⟩
  map_zero' := by
    ext v θ
    change (if θ = θ₀ then (0 : AddCircle (1 : ℚ)) else 0) = 0
    rw [ite_self]
  map_add' ψ φ := by
    ext v θ
    change (if θ = θ₀ then ψ.val v θ + φ.val v θ else 0) =
      (if θ = θ₀ then ψ.val v θ else 0) + (if θ = θ₀ then φ.val v θ else 0)
    split_ifs
    · rfl
    · rw [add_zero]

open Classical in
theorem restrictAt_val (θ₀ : i.level.Quot) (ψ : free v₀ i) (v : Place F) (θ : i.level.Quot) :
    (restrictAt v₀ θ₀ ψ).val v θ = if θ = θ₀ then ψ.val v θ else 0 := rfl

theorem smul_restrictAt_one (g : Gal(AlgebraicClosure F/F)) (ψ : free v₀ i) :
    g • restrictAt v₀ 1 (g⁻¹ • ψ) = restrictAt v₀ (g : i.level.Quot) ψ := by
  classical
  ext v θ
  rw [free.smul_val, restrictAt_val, restrictAt_val, free.smul_val, inv_inv, smul_inv_smul]
  exact if_congr (by rw [inv_smul_eq_iff, smul_one_quot]) rfl rfl

theorem sum_restrictAt (ψ : free v₀ i) : ∑ θ₀ : i.level.Quot, restrictAt v₀ θ₀ ψ = ψ := by
  classical
  ext v θ
  rw [AddSubgroup.val_finsetSum, Finset.sum_apply, Finset.sum_apply]
  simp only [restrictAt_val, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Restriction of a character to the coordinates at the trivial coset. -/
def dualAtOne : Dual F (free v₀ i) →* Dual F (free v₀ i) :=
  Dual.comap (restrictAt v₀ 1)

theorem prod_dualAtOne (x : Dual F (free v₀ i)) :
    ∏ θ : Gal(AlgebraicClosure F/F) ⧸ (i.level.subgroup : Subgroup Gal(AlgebraicClosure F/F)),
      θ.out • dualAtOne (θ.out⁻¹ • x) = x := by
  ext ψ : 1
  rw [Dual.prod_eval]
  have key (θ : i.level.Quot) : (θ.out • dualAtOne (θ.out⁻¹ • x)).eval ψ =
      x.eval (restrictAt v₀ θ ψ) := by
    rw [Dual.smul_eval, dualAtOne, Dual.comap_eval, Dual.smul_eval, smul_inv_smul, inv_inv,
      smul_restrictAt_one, QuotientGroup.out_eq']
  rw [Finset.prod_congr rfl fun θ _ => key θ, ← Dual.eval_sum, sum_restrictAt]

end Coinduced

section PairPart

open Classical in
theorem pairPart_mem (κ : free v₀ i) (w : InfinitePlace F) (θ₀ : i.level.Quot) :
    (fun v θ => if v = .inl w then (if θ = θ₀ then κ.val (.inl w) θ₀ else 0) +
      (if θ * conjQ ι i w = θ₀ then κ.val (.inl w) θ₀ else 0) else 0) ∈ free v₀ i := by
  refine ⟨fun v hv θ => ?_, fun v θ => ?_⟩
  · by_cases h : v = .inl w
    · subst h
      simp only [κ.property.1 _ hv θ₀, ite_self, add_zero]
    · simp only [h, ↓reduceIte]
  · change (i.level.order : ℕ) • (if v = .inl w then (if θ = θ₀ then κ.val (.inl w) θ₀ else 0) +
      (if θ * conjQ ι i w = θ₀ then κ.val (.inl w) θ₀ else 0) else 0) = 0
    have hk := κ.property.2 (.inl w) θ₀
    split_ifs <;> simp [hk]

variable (ι) in
open Classical in
/-- The element `a (δ_{θ₀} + δ_{θ₀ c})` at the infinite place `w`, with `a = κ(w, θ₀)`. -/
def pairPart (κ : free v₀ i) (w : InfinitePlace F) (θ₀ : i.level.Quot) : free v₀ i :=
  ⟨_, pairPart_mem (ι := ι) κ w θ₀⟩

open Classical in
theorem pairPart_val (κ : free v₀ i) (w : InfinitePlace F) (θ₀ : i.level.Quot) (v : Place F)
    (θ : i.level.Quot) : (pairPart ι κ w θ₀).val v θ =
      if v = .inl w then (if θ = θ₀ then κ.val (.inl w) θ₀ else 0) +
        (if θ * conjQ ι i w = θ₀ then κ.val (.inl w) θ₀ else 0) else 0 := rfl

theorem diff_pairPart (κ : free v₀ i) (w : InfinitePlace F) (θ₀ : i.level.Quot) (v : Place F)
    (θ : i.level.Quot) : diff ι i (pairPart ι κ w θ₀).val v θ = 0 := by
  classical
  cases v with
  | inr u =>
    change (pairPart ι κ w θ₀).val (.inr u) θ = 0
    simp only [pairPart_val, reduceCtorEq, ↓reduceIte]
  | inl w' =>
    change (pairPart ι κ w θ₀).val (.inl w') θ -
      (pairPart ι κ w θ₀).val (.inl w') (θ * conjQ ι i w') = 0
    rw [pairPart_val, pairPart_val]
    by_cases hw : w' = w
    · subst hw
      simp only [↓reduceIte, mul_assoc, conjQ_mul_self, mul_one]
      abel
    · have hne : (Sum.inl w' : Place F) ≠ .inl w := fun h => hw (Sum.inl_injective h)
      simp only [hne, ↓reduceIte, sub_self]

theorem balance_pairPart (κ : free v₀ i) (w : InfinitePlace F) (θ₀ : i.level.Quot) (v : Place F)
    (θ : i.level.Quot) : balance ι v₀ i (pairPart ι κ w θ₀).val v θ = 0 := by
  by_cases hv : v = .inr v₀
  · subst hv
    rw [balance_self, Finset.sum_eq_zero fun u _ => diff_pairPart κ w θ₀ u θ, neg_zero]
  · rw [balance_of_ne hv, diff_pairPart]

theorem conj_mul_eq_iff {Q : Type*} [Group Q] {c : Q} (hc : c * c = 1) (θ₀ θ : Q) :
    θ₀ * c * θ₀⁻¹ * θ = θ₀ ↔ θ * c = θ₀ := by
  have hc' : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  rw [← eq_inv_mul_iff_mul_eq, ← eq_mul_inv_iff_mul_eq, hc',
    show (θ₀ * c * θ₀⁻¹)⁻¹ * θ₀ = θ₀ * c⁻¹ by group, hc']

theorem conj_mul_mul_eq_iff {Q : Type*} [Group Q] {c : Q} (hc : c * c = 1) (θ₀ θ : Q) :
    θ₀ * c * θ₀⁻¹ * θ * c = θ₀ ↔ θ = θ₀ := by
  rw [← eq_mul_inv_iff_mul_eq, ← eq_inv_mul_iff_mul_eq,
    show (θ₀ * c * θ₀⁻¹)⁻¹ * (θ₀ * c⁻¹) = θ₀ * (c * c)⁻¹ by group, hc, inv_one, mul_one]

/-- The conjugate of the local conjugation at `w` by a lift of `θ₀`. -/
def pairConj (w : InfinitePlace F) (θ₀ : i.level.Quot) : Gal(AlgebraicClosure F/F) :=
  θ₀.out * decomp ι (.inl w) (localConj w) * θ₀.out⁻¹

theorem pairConj_quot (w : InfinitePlace F) (θ₀ : i.level.Quot) :
    (pairConj (ι := ι) w θ₀ : i.level.Quot) = θ₀ * conjQ ι i w * θ₀⁻¹ := by
  rw [pairConj, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    QuotientGroup.out_eq']
  rfl

theorem pairConj_smul_pairPart (κ : free v₀ i) (w : InfinitePlace F) (θ₀ : i.level.Quot) :
    (pairConj (ι := ι) w θ₀)⁻¹ • pairPart ι κ w θ₀ = pairPart ι κ w θ₀ := by
  classical
  ext v θ
  rw [free.smul_val, inv_inv, smul_quot_eq_mul, pairConj_quot]
  simp only [pairPart_val, conj_mul_eq_iff (conjQ_mul_self ι i w),
    conj_mul_mul_eq_iff (conjQ_mul_self ι i w)]
  rw [add_comm]

theorem pairConj_apply (w : InfinitePlace F) (hw : w.IsReal) (θ₀ : i.level.Quot) {n : ℕ}
    (hn : 0 < n) {x : AlgebraicClosure F} (hx : x ^ n = 1) :
    pairConj (ι := ι) w θ₀ x = x⁻¹ := by
  have hy : (θ₀.out⁻¹ x) ^ n = 1 := by rw [← map_pow, hx, map_one]
  rw [pairConj, AlgEquiv.mul_apply, AlgEquiv.mul_apply, decomp_localConj_apply ι w hw hn hy,
    map_inv₀, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

open Classical in
theorem sum_pairPart (κ : free v₀ i)
    (hsym : ∀ w θ, κ.val (.inl w) (θ * conjQ ι i w) = κ.val (.inl w) θ)
    (hfin : ∀ u θ, κ.val (.inr u) θ = 0) :
    ∑ w : InfinitePlace F, ∑ θ₀ : i.level.Quot, pairPart ι κ w θ₀ = 2 • κ := by
  ext v θ
  rw [AddSubgroup.val_finsetSum, Finset.sum_apply, Finset.sum_apply]
  simp only [AddSubgroup.val_finsetSum, Finset.sum_apply, pairPart_val]
  change _ = 2 • κ.val v θ
  cases v with
  | inr u =>
    simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, hfin, smul_zero]
  | inl w₁ =>
    simp only [Sum.inl.injEq]
    rw [Finset.sum_eq_single w₁ (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp only [↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, hsym, two_nsmul]

end PairPart

end Langlands.Endoscopy.Rigid.Global
