import Langlands.Automorphic.ConstantTerm

/-!
# Constant terms and cuspidality on a cover of the adelic general linear group

Let `K` be a number field, `p : E →* GL_r(𝔸_K)` a group homomorphism and
`s : GL_r(K) →* E` a homomorphism. When `s` lifts the rational embedding (`p ∘ s` is
`AdelicGL.rational K r`) and the kernel of `p` is central and of finite exponent, a lift of the
adelic unipotent radical of a standard maximal block parabolic subgroup to `E` agrees with `s`
on the rational unipotent matrices. A `UnipotentLiftFamily p s` certifies that `s` lifts the
rational embedding and collects continuous lifts of all these radicals that agree with `s` on
rational matrices. The constant term of a continuous function on `E` that is left invariant
under `s` is the integral over `N(K) \ N(𝔸_K)` of its left translates by the lifted radical, and
cuspidality is the vanishing of the constant terms along all proper block shapes.
-/

noncomputable section

universe u v

open MeasureTheory Langlands.Global Langlands.GeneralLinear Langlands.Automorphic

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  (p : E →* AdelicGL K r) (s : RationalGL K r →* E)

/-- The adelic block unipotent matrices of shape `a × b`, as a multiplicative group. -/
abbrev AdelicBlockUnipotent (K : Type u) [Field K] [NumberField K] (a b : ℕ) :=
  Multiplicative (Matrix (Fin a) (Fin b) (Adeles K))

/-- `u` lifts the adelic unipotent radical of the standard `(a, b)` block parabolic subgroup. -/
def IsUnipotentLift {a b : ℕ} (h : a + b = r) (u : AdelicBlockUnipotent K a b →* E) : Prop :=
  ∀ X : Matrix (Fin a) (Fin b) (Adeles K), p (u (Multiplicative.ofAdd X)) = blockUnipotent h X

section Rational

variable {p s}

/-- A map from a vector space over `K` to `E` that turns sums into products in reverse order,
sends `0` to `1` and has values killed by a positive integer `n` is trivial: every vector is `n`
times a vector. -/
theorem eq_one_of_divisible {M : Type*} [AddCommGroup M] [Module K M] {n : ℕ} (hn : 0 < n)
    (q : M → E) (hadd : ∀ x y, q (x + y) = q y * q x) (hzero : q 0 = 1)
    (hpow : ∀ x, q x ^ n = 1) (x : M) : q x = 1 := by
  have hnsmul : ∀ (m : ℕ) y, q (m • y) = q y ^ m := by
    intro m y
    induction m with
    | zero => rw [zero_smul, pow_zero, hzero]
    | succ m ih => rw [succ_nsmul, hadd, ih, pow_succ']
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hx : x = n • ((n : K)⁻¹ • x) := by
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hnK, one_smul]
  rw [hx, hnsmul]
  exact hpow _

/-- Two lifts of the same adelic unipotent radical coincide when the kernel of `p` is central and
killed by a positive integer. -/
theorem IsUnipotentLift.unique (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1) {a b : ℕ} {h : a + b = r}
    {u₁ u₂ : AdelicBlockUnipotent K a b →* E} (hu₁ : IsUnipotentLift p h u₁)
    (hu₂ : IsUnipotentLift p h u₂) : u₁ = u₂ := by
  let q : Matrix (Fin a) (Fin b) (Adeles K) → E := fun X =>
    u₁ (Multiplicative.ofAdd X) * (u₂ (Multiplicative.ofAdd X))⁻¹
  have hq1 : ∀ X, p (q X) = 1 := fun X => by
    simp only [q, map_mul, map_inv]
    rw [hu₁ X, hu₂ X, mul_inv_cancel]
  have hqadd : ∀ X Y, q (X + Y) = q Y * q X := fun X Y => by
    have hc := hcent (q Y) (hq1 Y) (u₁ (Multiplicative.ofAdd X))
    calc q (X + Y) = u₁ (Multiplicative.ofAdd X) * q Y * (u₂ (Multiplicative.ofAdd X))⁻¹ := by
          simp only [q, ofAdd_add, map_mul, mul_inv_rev, mul_assoc]
      _ = q Y * u₁ (Multiplicative.ofAdd X) * (u₂ (Multiplicative.ofAdd X))⁻¹ := by rw [← hc]
      _ = q Y * q X := by simp only [q, mul_assoc]
  ext X
  have h1 := eq_one_of_divisible (K := K) hn q hqadd
    (by simp only [q, ofAdd_zero, map_one, inv_one, mul_one]) (fun X => hker _ (hq1 X))
    (Multiplicative.toAdd X)
  exact mul_inv_eq_one.mp h1

/-- A unipotent lift agrees with the rational lift on rational unipotent matrices when the kernel
of `p` is central and killed by a positive integer: the discrepancy is a homomorphism from the
divisible group of rational matrices to a group of finite exponent. -/
theorem IsUnipotentLift.apply_rational (hs : ∀ γ, p (s γ) = AdelicGL.rational K r γ)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1) {a b : ℕ} {h : a + b = r}
    {u : AdelicBlockUnipotent K a b →* E} (hu : IsUnipotentLift p h u)
    (C : Matrix (Fin a) (Fin b) K) :
    u (Multiplicative.ofAdd (C.map (diagonal K))) = s (blockUnipotent h C) := by
  let q : Matrix (Fin a) (Fin b) K → E := fun D =>
    u (Multiplicative.ofAdd (D.map (diagonal K))) * (s (blockUnipotent h D))⁻¹
  have hq1 : ∀ D, p (q D) = 1 := fun D => by
    simp only [q, map_mul, map_inv, hs, rational_blockUnipotent]
    rw [hu (D.map (diagonal K)), mul_inv_cancel]
  have hqadd : ∀ D₁ D₂, q (D₁ + D₂) = q D₂ * q D₁ := fun D₁ D₂ => by
    have hmap : (D₁ + D₂).map (diagonal K) = D₁.map (diagonal K) + D₂.map (diagonal K) :=
      Matrix.map_add _ (map_add (diagonal K)) _ _
    have hc := hcent (q D₂) (hq1 D₂) (u (Multiplicative.ofAdd (D₁.map (diagonal K))))
    calc q (D₁ + D₂) = u (Multiplicative.ofAdd (D₁.map (diagonal K))) * q D₂ *
          (s (blockUnipotent h D₁))⁻¹ := by
          simp only [q, hmap, ofAdd_add, map_mul, blockUnipotent_add, mul_inv_rev, mul_assoc]
      _ = q D₂ * u (Multiplicative.ofAdd (D₁.map (diagonal K))) *
          (s (blockUnipotent h D₁))⁻¹ := by rw [← hc]
      _ = q D₂ * q D₁ := by simp only [q, mul_assoc]
  have hq := eq_one_of_divisible (K := K) hn q hqadd
    (by simp only [q, Matrix.map_zero _ (map_zero (diagonal K)), ofAdd_zero, map_one,
      blockUnipotent_zero, inv_one, mul_one]) (fun D => hker _ (hq1 D)) C
  exact mul_inv_eq_one.mp hq

end Rational

variable [TopologicalSpace E]

/-- A family of lifts to `E` of the adelic unipotent radicals of the standard maximal block
parabolic subgroups, for a lift `s` of the rational embedding: `p ∘ s` is the rational embedding
of `GL_r(K)`, and for every block shape `a + b = r` there is a continuous homomorphism that lifts
`blockUnipotent h` through `p` and agrees with `s` on the rational unipotent matrices. -/
structure UnipotentLiftFamily where
  /-- `s` lifts the rational embedding `GL_r(K) →* GL_r(𝔸_K)` through `p`. -/
  comp_rational : p.comp s = AdelicGL.rational K r
  /-- The lift of the unipotent radical of block shape `(a, b)`. -/
  lift : ∀ {a b : ℕ}, a + b = r → (AdelicBlockUnipotent K a b →* E)
  isUnipotentLift : ∀ {a b : ℕ} (h : a + b = r), IsUnipotentLift p h (lift h)
  continuous_lift : ∀ {a b : ℕ} (h : a + b = r), Continuous (lift h)
  lift_rational : ∀ {a b : ℕ} (h : a + b = r) (C : Matrix (Fin a) (Fin b) K),
    lift h (Multiplicative.ofAdd (C.map (diagonal K))) = s (blockUnipotent h C)

variable {p s} in
/-- When `p ∘ s` is the rational embedding and the kernel of `p` is central and killed by a
positive integer, continuous lifts of all the radicals form a `UnipotentLiftFamily`: the field
`comp_rational` is the hypothesis `hs`, and agreement with `s` on rational matrices is
`IsUnipotentLift.apply_rational`. -/
def UnipotentLiftFamily.ofCentralKernel (hs : ∀ γ, p (s γ) = AdelicGL.rational K r γ)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1)
    (lift : ∀ {a b : ℕ}, a + b = r → (AdelicBlockUnipotent K a b →* E))
    (hlift : ∀ {a b : ℕ} (h : a + b = r), IsUnipotentLift p h (lift h))
    (hcont : ∀ {a b : ℕ} (h : a + b = r), Continuous (lift h)) : UnipotentLiftFamily p s where
  comp_rational := MonoidHom.ext hs
  lift := lift
  isUnipotentLift := hlift
  continuous_lift := hcont
  lift_rational h C := (hlift h).apply_rational hs hcent hn hker C

variable {p s} in
/-- A lift family certifies that `s` lifts the rational embedding. -/
theorem UnipotentLiftFamily.map_rational (U : UnipotentLiftFamily p s) (γ : RationalGL K r) :
    p (s γ) = AdelicGL.rational K r γ :=
  DFunLike.congr_fun U.comp_rational γ

variable {p s} in
/-- Two lift families have the same lifts when the kernel of `p` is central and killed by a
positive integer (`IsUnipotentLift.unique`). -/
theorem UnipotentLiftFamily.lift_eq (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ}
    (hn : 0 < n) (hker : ∀ x, p x = 1 → x ^ n = 1) (U₁ U₂ : UnipotentLiftFamily p s) {a b : ℕ}
    (h : a + b = r) : U₁.lift h = U₂.lift h :=
  (U₁.isUnipotentLift h).unique hcent hn hker (U₂.isUnipotentLift h)

/-- The continuous functions on `E` that are left invariant under the image of `s`, that is, the
continuous functions on `s(GL_r(K)) \ E`. On a cover, `s` is a lift of the rational embedding,
which the constant terms below certify through a `UnipotentLiftFamily p s`. -/
def rationalInvariantFunctions : Submodule ℂ C(E, ℂ) where
  carrier := {φ | ∀ γ e, φ (s γ * e) = φ e}
  add_mem' := fun {φ₁ φ₂} h₁ h₂ γ e => by
    simp only [ContinuousMap.add_apply, h₁ γ e, h₂ γ e]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c φ hφ γ e => by
    simp only [ContinuousMap.smul_apply, hφ γ e]

omit [NumberField K] in
theorem mem_rationalInvariantFunctions (φ : C(E, ℂ)) :
    φ ∈ rationalInvariantFunctions s ↔ ∀ γ e, φ (s γ * e) = φ e :=
  Iff.rfl

/-- The constant-term integrand `X ↦ φ (u(X̃) e)` on matrices over `𝔸_K / K`, computed through
the chosen lift `X̃ = matrixLift X`. It is the integrand of a constant term when `u` is the lift
of a unipotent radical that agrees with `s` on rational matrices and `φ` is left invariant under
`s`: then it does not depend on the chosen lift (`constantTermIntegrand_mk`). -/
def constantTermIntegrand {a b : ℕ} (u : AdelicBlockUnipotent K a b →* E) (φ : E → ℂ) (e : E)
    (X : Matrix (Fin a) (Fin b) (AdeleQuotient K)) : ℂ :=
  φ (u (Multiplicative.ofAdd (matrixLift X)) * e)

section Integrand

variable {p s}
variable {a b : ℕ} {u : AdelicBlockUnipotent K a b →* E} {φ : E → ℂ}

omit [TopologicalSpace E] in
/-- By rational invariance the integrand does not depend on the chosen lift. -/
theorem constantTermIntegrand_mk {h : a + b = r}
    (hrat : ∀ C : Matrix (Fin a) (Fin b) K,
      u (Multiplicative.ofAdd (C.map (diagonal K))) = s (blockUnipotent h C))
    (hφ : ∀ γ e, φ (s γ * e) = φ e) (e : E) (Y : Matrix (Fin a) (Fin b) (Adeles K)) :
    constantTermIntegrand u φ e (matrixQuotientMap Y) = φ (u (Multiplicative.ofAdd Y) * e) := by
  obtain ⟨C, hC⟩ := exists_rational_of_matrixQuotientMap_eq
    (matrixQuotientMap_matrixLift (matrixQuotientMap Y)).symm
  unfold constantTermIntegrand
  rw [hC, ofAdd_add, map_mul, hrat, mul_assoc, hφ]

theorem continuous_constantTermIntegrand [ContinuousMul E] {h : a + b = r}
    (hrat : ∀ C : Matrix (Fin a) (Fin b) K,
      u (Multiplicative.ofAdd (C.map (diagonal K))) = s (blockUnipotent h C))
    (hφ : ∀ γ e, φ (s γ * e) = φ e) (hφc : Continuous φ) (huc : Continuous u) (e : E) :
    Continuous (constantTermIntegrand u φ e) := by
  rw [← (isOpenQuotientMap_matrixQuotientMap (K := K) a b).continuous_comp_iff]
  have hcomp : constantTermIntegrand u φ e ∘ matrixQuotientMap =
      fun Y => φ (u (Multiplicative.ofAdd Y) * e) :=
    funext fun Y => constantTermIntegrand_mk hrat hφ e Y
  rw [hcomp]
  exact hφc.comp ((huc.comp continuous_ofAdd).mul continuous_const)

theorem integrable_constantTermIntegrand [ContinuousMul E] [CompactSpace (AdeleQuotient K)]
    {h : a + b = r}
    (hrat : ∀ C : Matrix (Fin a) (Fin b) K,
      u (Multiplicative.ofAdd (C.map (diagonal K))) = s (blockUnipotent h C))
    (hφ : ∀ γ e, φ (s γ * e) = φ e) (hφc : Continuous φ) (huc : Continuous u) (e : E) :
    Integrable (constantTermIntegrand u φ e) (matrixQuotientHaar K a b) := by
  let : MeasurableSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := borel _
  have : BorelSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := ⟨rfl⟩
  have := matrixQuotientHaar_isAddHaarMeasure K a b
  exact (continuous_constantTermIntegrand hrat hφ hφc huc e).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Integrand

variable [ContinuousMul E] [CompactSpace (AdeleQuotient K)]

variable {p s} in
/-- The constant term along the lifted unipotent radical of block shape `(a, b)`: the linear map
sending a continuous `s`-invariant function `φ` to `e ↦ ∫_{N(K) \ N(𝔸_K)} φ (u e) du`, for the
normalized Haar probability measure on matrices over `𝔸_K / K`. -/
def constantTerm (U : UnipotentLiftFamily p s) {a b : ℕ} (h : a + b = r) :
    rationalInvariantFunctions s →ₗ[ℂ] (E → ℂ) where
  toFun φ e :=
    ∫ X, constantTermIntegrand (U.lift h) (φ : C(E, ℂ)) e X ∂(matrixQuotientHaar K a b)
  map_add' φ₁ φ₂ := funext fun e => by
    rw [Pi.add_apply, ← integral_add
      (integrable_constantTermIntegrand (U.lift_rational h) φ₁.2 (φ₁ : C(E, ℂ)).continuous
        (U.continuous_lift h) e)
      (integrable_constantTermIntegrand (U.lift_rational h) φ₂.2 (φ₂ : C(E, ℂ)).continuous
        (U.continuous_lift h) e)]
    rfl
  map_smul' c φ := funext fun e => by
    rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    rfl

section ConstantTerm

variable {p s} (U : UnipotentLiftFamily p s) {a b : ℕ} (h : a + b = r)

theorem constantTerm_apply (φ : rationalInvariantFunctions s) (e : E) :
    constantTerm U h φ e =
      ∫ X, constantTermIntegrand (U.lift h) (φ : C(E, ℂ)) e X ∂(matrixQuotientHaar K a b) :=
  rfl

/-- The constant term does not depend on the lift family when the kernel of `p` is central and
killed by a positive integer. -/
theorem constantTerm_congr (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1) (U' : UnipotentLiftFamily p s) :
    constantTerm U h = constantTerm U' h := by
  ext φ e
  simp only [constantTerm_apply, UnipotentLiftFamily.lift_eq hcent hn hker U U' h]

/-- A continuous `s`-invariant function is cuspidal when its constant terms along every proper
block shape (`a + b = r` with `a` and `b` positive) vanish identically. -/
def IsCuspidal (φ : rationalInvariantFunctions s) : Prop :=
  ∀ (a b : ℕ) (h : a + b = r), 0 < a → 0 < b → constantTerm U h φ = 0

/-- The cuspidal continuous `s`-invariant functions. -/
def cuspidalFunctions : Submodule ℂ (rationalInvariantFunctions s) where
  carrier := {φ | IsCuspidal U φ}
  add_mem' := fun {φ₁ φ₂} h₁ h₂ a b h ha hb => by
    rw [map_add, h₁ a b h ha hb, h₂ a b h ha hb, add_zero]
  zero_mem' := fun a b h _ _ => map_zero (constantTerm U h)
  smul_mem' := fun c φ hφ a b h ha hb => by
    rw [map_smul, hφ a b h ha hb, smul_zero]

theorem mem_cuspidalFunctions (φ : rationalInvariantFunctions s) :
    φ ∈ cuspidalFunctions U ↔ IsCuspidal U φ :=
  Iff.rfl

end ConstantTerm

section Identity

variable (K r)

/-- The block unipotent matrices of shape `(a, b)` as a homomorphism into `GL_r(𝔸_K)`. -/
def adelicBlockUnipotentHom {a b : ℕ} (h : a + b = r) :
    AdelicBlockUnipotent K a b →* AdelicGL K r where
  toFun X := blockUnipotent h (Multiplicative.toAdd X)
  map_one' := blockUnipotent_zero h
  map_mul' X Y := blockUnipotent_add h (Multiplicative.toAdd X) (Multiplicative.toAdd Y)

/-- For `GL_r(𝔸_K)` itself, with the identity projection and the rational embedding, the block
unipotent matrices form a lift family. -/
def UnipotentLiftFamily.identity :
    UnipotentLiftFamily (MonoidHom.id (AdelicGL K r)) (AdelicGL.rational K r) where
  comp_rational := MonoidHom.id_comp _
  lift h := adelicBlockUnipotentHom K r h
  isUnipotentLift _ _ := rfl
  continuous_lift h := (continuous_blockUnipotent h).comp continuous_toAdd
  lift_rational h C := (rational_blockUnipotent h C).symm

variable {K r}

/-- A continuous rational-left-invariant function on `GL_r(𝔸_K)` from the Library's ambient
space, as an element of `rationalInvariantFunctions`. -/
def ofContinuousRationalFunction (f : ContinuousRationalFunctions K r) :
    rationalInvariantFunctions (AdelicGL.rational K r) :=
  ⟨ContinuousRationalFunctions.toContinuousMap K r f,
    fun γ e => ContinuousRationalFunctions.evaluate_rational K r f γ e⟩

/-- For `GL_r(𝔸_K)` itself the constant term is the Library's constant term on `GL_r`. -/
theorem constantTerm_identity {a b : ℕ} (h : a + b = r) (f : ContinuousRationalFunctions K r)
    (g : AdelicGL K r) :
    constantTerm (UnipotentLiftFamily.identity K r) h (ofContinuousRationalFunction f) g =
      Langlands.Automorphic.constantTerm K r h f g :=
  rfl

/-- For `GL_r(𝔸_K)` itself cuspidality is the Library's cuspidality on `GL_r`. -/
theorem isCuspidal_identity_iff (f : ContinuousRationalFunctions K r) :
    IsCuspidal (UnipotentLiftFamily.identity K r) (ofContinuousRationalFunction f) ↔
      Langlands.Automorphic.IsCuspidal K r f := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun h =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [funext_iff]
  exact forall_congr' fun g => by rw [constantTerm_identity, Pi.zero_apply]

end Identity

end Langlands.Covering.GenuineAutomorphic
