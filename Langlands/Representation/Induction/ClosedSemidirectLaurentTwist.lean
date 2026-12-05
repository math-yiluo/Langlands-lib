import Langlands.LinearAlgebra.LaurentFamilySpecialization
import Langlands.Representation.Induction.ClosedSemidirect
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Jacquet.CanonicalLiftDefinitions
import Langlands.Representation.Category.Twist
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.DoubleCoset

/-! # Fixed vectors in unramified families of normalized inductions

Let `T` be a closed semidirect triple `P = MU` of a topological group `G`, `A` a smooth
representation of `M`, and `K` a compact open subgroup of `G`. Twist `A` by characters
`ψ i = c i ^ λ * ψ₀` of `M`, where `λ : M → ℤ` is a homomorphism with open kernel and
`c i` are nonzero complex numbers. When `P \ G` is compact, multiplication by `c i ^ ℓ` for an
integer-valued function `ℓ` on `G` identifies the `K`-fixed vectors of the normalized
inductions of all these twists with those of the twist by `ψ₀`. After this identification,
the action of `g` followed by the `K`-average is a Laurent family in `c`. -/

noncomputable section

open scoped BigOperators

namespace Langlands.ClosedSemidirect.LaurentTwist

open Langlands.LaurentFamily

universe uG uV uι

section Level

variable {G : Type uG} [Group G] (P K : Subgroup G) (μ : P →* Multiplicative ℤ)

/-- An element `h` of `P` with `out = h * x * k` for some `k ∈ K`, where `out` is the chosen
representative of the double coset `P x K`. -/
def levelWitness (x : G) : P :=
  ⟨Classical.choose (DoubleCoset.mk_out_eq_mul P K x),
    (Classical.choose_spec (DoubleCoset.mk_out_eq_mul P K x)).1⟩

theorem levelWitness_spec (x : G) :
    ∃ k ∈ K, (DoubleCoset.mk P K x).out = (levelWitness P K x : G) * x * k :=
  (Classical.choose_spec (DoubleCoset.mk_out_eq_mul P K x)).2

/-- The level of `x`: minus the value of `μ` on `levelWitness P K x`. -/
def level (x : G) : ℤ :=
  -Multiplicative.toAdd (μ (levelWitness P K x))

/-- The change `level (x * g) - level x` of the level under right translation by `g`. -/
def shift (g x : G) : ℤ :=
  level P K μ (x * g) - level P K μ x

variable {P K μ}

theorem map_eq_of_mul_eq (hμ : ∀ (x : G) (p : P), x⁻¹ * (p : G) * x ∈ K → μ p = 1)
    {x : G} {a b : P} {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K)
    (h : (a : G) * x * k = b * x * k') : μ a = μ b := by
  have ha : (a : G) = b * x * k' * k⁻¹ * x⁻¹ := by
    rw [← h]
    group
  have h' : x⁻¹ * ((b⁻¹ * a : P) : G) * x = k' * k⁻¹ := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ha]
    group
  have h1 := hμ x (b⁻¹ * a) (h' ▸ K.mul_mem hk' (K.inv_mem hk))
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.symm

theorem level_mul (hμ : ∀ (x : G) (p : P), x⁻¹ * (p : G) * x ∈ K → μ p = 1)
    (p : P) (x : G) :
    level P K μ ((p : G) * x) = Multiplicative.toAdd (μ p) + level P K μ x := by
  obtain ⟨k₁, hk₁, h₁⟩ := levelWitness_spec P K ((p : G) * x)
  obtain ⟨k₂, hk₂, h₂⟩ := levelWitness_spec P K x
  rw [DoubleCoset.mk_mem_mul p x, h₂] at h₁
  have h := map_eq_of_mul_eq hμ hk₁ hk₂
    (a := levelWitness P K ((p : G) * x) * p) (b := levelWitness P K x)
    (by rw [Subgroup.coe_mul, h₁]; group)
  simp only [level]
  rw [← h, map_mul, toAdd_mul]
  ring

theorem level_mul_mem (hμ : ∀ (x : G) (p : P), x⁻¹ * (p : G) * x ∈ K → μ p = 1)
    (x : G) {k : G} (hk : k ∈ K) : level P K μ (x * k) = level P K μ x := by
  obtain ⟨k₁, hk₁, h₁⟩ := levelWitness_spec P K (x * k)
  obtain ⟨k₂, hk₂, h₂⟩ := levelWitness_spec P K x
  rw [DoubleCoset.mk_mul_mem ⟨k, hk⟩ x, h₂] at h₁
  have h := map_eq_of_mul_eq hμ (K.mul_mem hk hk₁) hk₂
    (a := levelWitness P K (x * k)) (b := levelWitness P K x)
    (by rw [h₁]; group)
  simp only [level, h]

theorem shift_mul (hμ : ∀ (x : G) (p : P), x⁻¹ * (p : G) * x ∈ K → μ p = 1)
    (g : G) (p : P) (x : G) : shift P K μ g ((p : G) * x) = shift P K μ g x := by
  simp only [shift]
  rw [mul_assoc, level_mul hμ p (x * g), level_mul hμ p x]
  ring

theorem shift_mul_mem (hμ : ∀ (x : G) (p : P), x⁻¹ * (p : G) * x ∈ K → μ p = 1)
    (g x : G) {k : G} (hk : k ∈ K) (hk' : g⁻¹ * k * g ∈ K) :
    shift P K μ g (x * k) = shift P K μ g x := by
  have h : x * k * g = x * g * (g⁻¹ * k * g) := by group
  simp only [shift]
  rw [h, level_mul_mem hμ _ hk', level_mul_mem hμ _ hk]

end Level

section Kernel

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A homomorphism to `ℤ` with open kernel on a subgroup is trivial on its elements whose
conjugate by `x` lies in a compact subgroup `K`, when the subgroup is closed. -/
theorem map_eq_one_of_conj_mem {P : Subgroup G} (hP : IsClosed (P : Set G))
    {K : Subgroup G} (hK : IsCompact (K : Set G)) (μ : P →* Multiplicative ℤ)
    (hμ : IsOpen (μ.ker : Set P)) (x : G) (p : P) (hp : x⁻¹ * (p : G) * x ∈ K) : μ p = 1 := by
  classical
  -- the elements of `P` conjugated into `K` by `x` form a compact set
  let S : Set P := {q | x⁻¹ * (q : G) * x ∈ K}
  have hSeq : S = Subtype.val ⁻¹' ((fun k => x * k * x⁻¹) '' (K : Set G)) := by
    ext q
    constructor
    · intro hq
      exact ⟨x⁻¹ * q * x, hq, by group⟩
    · rintro ⟨k, hk, hkq⟩
      change x⁻¹ * (q : G) * x ∈ K
      rw [← hkq]
      have hk' : x⁻¹ * (x * k * x⁻¹) * x = k := by group
      rw [hk']
      exact hk
  have hS : IsCompact S := by
    rw [hSeq]
    exact hP.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.image (by fun_prop))
  -- `μ` is locally constant, so it takes finitely many values on `S`
  let f : P → ℤ := fun q => Multiplicative.toAdd (μ q)
  have hf : Continuous f := by
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro q
    refine ⟨(fun y : P => y * q⁻¹) ⁻¹' (μ.ker : Set P),
      hμ.preimage (continuous_id.mul continuous_const), ?_, ?_⟩
    · simp
    · intro y hy
      change μ (y * q⁻¹) = 1 at hy
      have heq : μ y = μ q := mul_inv_eq_one.mp (by simpa only [map_mul, map_inv] using hy)
      simp only [f, heq]
  have hfin : (f '' S).Finite := (hS.image hf).finite_of_discrete
  by_contra hne
  have ht : Multiplicative.toAdd (μ p) ≠ 0 := fun h0 =>
    hne (by rw [← ofAdd_toAdd (μ p), h0, ofAdd_zero])
  have hinj : Function.Injective (fun n : ℕ => f (p ^ n)) := by
    intro a b hab
    simp only [f, map_pow, Int.toAdd_pow] at hab
    exact_mod_cast mul_left_cancel₀ ht hab
  refine Set.infinite_of_injective_forall_mem (s := f '' S) hinj (fun n => ⟨p ^ n, ?_, rfl⟩) hfin
  change x⁻¹ * ((p ^ n : P) : G) * x ∈ K
  have hc : (x⁻¹ * (p : G) * x⁻¹⁻¹) ^ n = x⁻¹ * (p : G) ^ n * x⁻¹⁻¹ := conj_pow
  rw [inv_inv] at hc
  rw [Subgroup.coe_pow, ← hc]
  exact K.pow_mem hp n

/-- The open subgroup of the elements `k` of `K` with `g⁻¹ * k * g ∈ K`. -/
def conjInf (K : OpenSubgroup G) (g : G) : OpenSubgroup G :=
  K ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom (by
    change Continuous fun x : G => g⁻¹ * x * g⁻¹⁻¹
    fun_prop)

theorem mem_conjInf {K : OpenSubgroup G} {g k : G} :
    k ∈ conjInf K g ↔ k ∈ K ∧ g⁻¹ * k * g ∈ K := by
  rw [conjInf, OpenSubgroup.mem_inf, OpenSubgroup.mem_comap]
  change k ∈ K ∧ g⁻¹ * k * g⁻¹⁻¹ ∈ K ↔ _
  rw [inv_inv]

/-- When `P \ G` is compact, the change of level under right translation by `g` takes only
finitely many values. -/
theorem exists_finset_shift (P : Subgroup G) [CompactSpace (Induction.LeftQuotient P)]
    (K : OpenSubgroup G) (μ : P →* Multiplicative ℤ)
    (hμ : ∀ (x : G) (p : P), x⁻¹ * (p : G) * x ∈ K.toSubgroup → μ p = 1) (g : G) :
    ∃ R : Finset ℤ, ∀ x, shift P K.toSubgroup μ g x ∈ R := by
  classical
  obtain ⟨t, ht⟩ := Induction.exists_finset_doubleCoset_cover P (conjInf K g)
  refine ⟨t.image (shift P K.toSubgroup μ g), fun x => ?_⟩
  obtain ⟨i, hi, p, hp, k, hk, rfl⟩ := ht x
  obtain ⟨hk₁, hk₂⟩ := mem_conjInf.mp hk
  rw [shift_mul_mem hμ g _ hk₁ hk₂, shift_mul hμ g ⟨p, hp⟩ i]
  exact Finset.mem_image_of_mem _ hi

end Kernel

section Average

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uι} [AddCommGroup W] [Module ℂ W]

/-- A linear map commuting with the action of a compact open subgroup `K` commutes with the
`K`-averages. -/
theorem averageMap_map_of_equivariant (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (F : V →ₗ[ℂ] W) (hF : ∀ k ∈ K, ∀ v, F (ρ k v) = σ k (F v)) (v : V) :
    F (Compact.averageMap ρ hρ K hK v) = Compact.averageMap σ hσ K hK (F v) := by
  let := Compact.finite_orbit_of_smooth ρ hρ K hK v
  let := Compact.finite_orbit_of_smooth σ hσ K hK (F v)
  exact Compact.orbitMean_map (ρ.comp K.toSubgroup.subtype) (σ.comp K.toSubgroup.subtype) F
    (fun k x => hF k.1 k.2 x) v

/-- A linear map commuting with the action of `K` restricts to the `K`-fixed vectors. -/
def restrictFixed (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (K : Subgroup G)
    (F : V →ₗ[ℂ] W) (hF : ∀ k ∈ K, ∀ v, F (ρ k v) = σ k (F v)) :
    fixedVectors ρ K →ₗ[ℂ] fixedVectors σ K :=
  (F.comp (fixedVectors ρ K).subtype).codRestrict (fixedVectors σ K) (fun v k => by
    change σ k.val (F v.val) = F v.val
    rw [← hF k.val k.property v.val]
    exact congrArg F (v.property k))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp] theorem coe_restrictFixed (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (K : Subgroup G) (F : V →ₗ[ℂ] W) (hF : ∀ k ∈ K, ∀ v, F (ρ k v) = σ k (F v))
    (v : fixedVectors ρ K) : (restrictFixed ρ σ K F hF v : W) = F v := rfl

end Average

section Multiplier

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [IsTopologicalGroup G] {T : Triple G} (χ : Character T)

/-- Evaluation at a point, as a linear map on a normalized induction. -/
def evalAt (B : SmoothRep.{0, uG, uV} ℂ T.M) (x : G) :
    χ.normalizedInductionFunctor.obj B →ₗ[ℂ] B where
  toFun f := χ.eval T.halfModulus B.representation f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalAt_apply (B : SmoothRep.{0, uG, uV} ℂ T.M) (x : G)
    (f : χ.normalizedInductionFunctor.obj B) :
    evalAt χ B x f = χ.eval T.halfModulus B.representation f x := rfl

theorem induced_ext {B : SmoothRep.{0, uG, uV} ℂ T.M} {f f' : χ.normalizedInductionFunctor.obj B}
    (h : ∀ x, χ.eval T.halfModulus B.representation f x =
      χ.eval T.halfModulus B.representation f' x) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

variable {A : SmoothRep.{0, uG, uV} ℂ T.M}

/-- Pointwise multiplication by a scalar function `μ` on `G`, from the normalized induction of
the twist of `A` by `ψ₁` to that of its twist by `ψ₂`. The function `μ` transforms on the left
under `P` by `ψ₂ / ψ₁` and is invariant on the right under an open subgroup `H`. -/
def multiplier (ψ₁ ψ₂ : T.M →* ℂˣ) (h₁ : IsOpen (ψ₁.ker : Set T.M))
    (h₂ : IsOpen (ψ₂.ker : Set T.M)) (μ : G → ℂ)
    (hμ : ∀ (u : T.U) (m : T.M) (x : G), μ ((u : G) * m * x) * ψ₁ m = ψ₂ m * μ x)
    (H : OpenSubgroup G) (hH : ∀ (k : H) (x : G), μ (x * k) = μ x) :
    χ.normalizedInductionFunctor.obj (A.twist ψ₁ h₁) →ₗ[ℂ]
      χ.normalizedInductionFunctor.obj (A.twist ψ₂ h₂) where
  toFun f := χ.normalizedFunctionOf (A.twist ψ₂ h₂)
    (fun x => μ x • χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f x)
    (fun u m g => by
      rw [χ.normalizedInductionFunctor_covariant]
      change μ _ • (((χ.theta u : ℂ) * T.halfModulus m) • ((ψ₁ m : ℂ) •
          A.representation m (χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f g))) =
        ((χ.theta u : ℂ) * T.halfModulus m) • ((ψ₂ m : ℂ) • A.representation m
          (μ g • χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f g))
      rw [map_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      linear_combination ((χ.theta u : ℂ) * T.halfModulus m) * hμ u m g)
    (H ⊓ (χ.normalizedInductionFunctor_exists_openSubgroup _ f).choose)
    (fun k g => by
      change μ (g * k) • χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f (g * k) =
        μ g • χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f g
      rw [hH ⟨k.1, k.2.1⟩ g,
        (χ.normalizedInductionFunctor_exists_openSubgroup _ f).choose_spec ⟨k.1, k.2.2⟩ g])
  map_add' f f' := induced_ext χ fun x => smul_add _ _ _
  map_smul' a f := induced_ext χ fun x => by
    change μ x • (a • χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f x) =
      a • (μ x • χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f x)
    rw [smul_smul, smul_smul, mul_comm]

@[simp] theorem eval_multiplier (ψ₁ ψ₂ : T.M →* ℂˣ) (h₁ : IsOpen (ψ₁.ker : Set T.M))
    (h₂ : IsOpen (ψ₂.ker : Set T.M)) (μ : G → ℂ)
    (hμ : ∀ (u : T.U) (m : T.M) (x : G), μ ((u : G) * m * x) * ψ₁ m = ψ₂ m * μ x)
    (H : OpenSubgroup G) (hH : ∀ (k : H) (x : G), μ (x * k) = μ x)
    (f : χ.normalizedInductionFunctor.obj (A.twist ψ₁ h₁)) (x : G) :
    χ.eval T.halfModulus (A.twist ψ₂ h₂).representation (multiplier χ ψ₁ ψ₂ h₁ h₂ μ hμ H hH f) x =
      μ x • χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f x := rfl

/-- A multiplier commutes with right translation by elements under which `μ` is invariant. -/
theorem multiplier_equivariant (ψ₁ ψ₂ : T.M →* ℂˣ) (h₁ : IsOpen (ψ₁.ker : Set T.M))
    (h₂ : IsOpen (ψ₂.ker : Set T.M)) (μ : G → ℂ)
    (hμ : ∀ (u : T.U) (m : T.M) (x : G), μ ((u : G) * m * x) * ψ₁ m = ψ₂ m * μ x)
    (H : OpenSubgroup G) (hH : ∀ (k : H) (x : G), μ (x * k) = μ x)
    (k : G) (hk : k ∈ H) (f : χ.normalizedInductionFunctor.obj (A.twist ψ₁ h₁)) :
    multiplier χ ψ₁ ψ₂ h₁ h₂ μ hμ H hH
        ((χ.normalizedInductionFunctor.obj (A.twist ψ₁ h₁)).representation k f) =
      (χ.normalizedInductionFunctor.obj (A.twist ψ₂ h₂)).representation k
        (multiplier χ ψ₁ ψ₂ h₁ h₂ μ hμ H hH f) :=
  induced_ext χ fun x => by
    change μ x • χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f (x * k) =
      μ (x * k) • χ.eval T.halfModulus (A.twist ψ₁ h₁).representation f (x * k)
    rw [hH ⟨k, hk⟩ x]

end Multiplier

theorem val_zpow_neg_add_mul (c : ℂˣ) (a b : ℤ) (z : ℂ) :
    ((c ^ (-(a + b)) : ℂˣ) : ℂ) * (((c ^ a : ℂˣ) : ℂ) * z) = z * ((c ^ (-b) : ℂˣ) : ℂ) := by
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add, show -(a + b) + a = -b by ring, mul_comm]

section Transport

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [IsTopologicalGroup G] {T : Triple G}

omit [LocallyCompactSpace G] [IsTopologicalGroup G] in
theorem level_combine (ν : T.M →* Multiplicative ℤ) (K : Subgroup G)
    (hν : ∀ (x : G) (p : T.P), x⁻¹ * (p : G) * x ∈ K → ν (T.projection p) = 1)
    (u : T.U) (m : T.M) (x : G) :
    level T.P K (ν.comp T.projection) ((u : G) * m * x) =
      Multiplicative.toAdd (ν m) + level T.P K (ν.comp T.projection) x := by
  have h := level_mul (μ := ν.comp T.projection) hν (T.combine u m) x
  simp only [T.combine_val, MonoidHom.comp_apply, T.projection_combine] at h
  exact h

variable (χ : Character T) (A : SmoothRep.{0, uG, uV} ℂ T.M) (ν : T.M →* Multiplicative ℤ)
  (K : OpenSubgroup G)
  (hν : ∀ (x : G) (p : T.P), x⁻¹ * (p : G) * x ∈ K.toSubgroup → ν (T.projection p) = 1)
  (ψ₀ : T.M →* ℂˣ) (h₀ : IsOpen (ψ₀.ker : Set T.M))

/-- Multiplication by `c ^ ℓ`, where `ℓ` is the level function of `ν` and `K`, from the
normalized induction of the twist by `ψ₀` to that of the twist by `ψ = c ^ ν * ψ₀`. -/
def forward (c : ℂˣ) (ψ : T.M →* ℂˣ) (hψo : IsOpen (ψ.ker : Set T.M))
    (hψ : ∀ m, (ψ m : ℂ) = ((c ^ Multiplicative.toAdd (ν m) : ℂˣ) : ℂ) * ψ₀ m) :
    χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀) →ₗ[ℂ]
      χ.normalizedInductionFunctor.obj (A.twist ψ hψo) :=
  multiplier χ ψ₀ ψ h₀ hψo
    (fun x => ((c ^ level T.P K.toSubgroup (ν.comp T.projection) x : ℂˣ) : ℂ))
    (fun u m x => by
      simp only [level_combine ν K.toSubgroup hν u m x, hψ m, zpow_add, Units.val_mul]
      ring)
    K (fun k x => by
      simp only [level_mul_mem (P := T.P) (K := K.toSubgroup) (μ := ν.comp T.projection) hν x
        k.2])

/-- Multiplication by `c ^ (-ℓ)`, inverse to `forward`. -/
def backward (c : ℂˣ) (ψ : T.M →* ℂˣ) (hψo : IsOpen (ψ.ker : Set T.M))
    (hψ : ∀ m, (ψ m : ℂ) = ((c ^ Multiplicative.toAdd (ν m) : ℂˣ) : ℂ) * ψ₀ m) :
    χ.normalizedInductionFunctor.obj (A.twist ψ hψo) →ₗ[ℂ]
      χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀) :=
  multiplier χ ψ ψ₀ hψo h₀
    (fun x => ((c ^ (-level T.P K.toSubgroup (ν.comp T.projection) x) : ℂˣ) : ℂ))
    (fun u m x => by
      simp only [level_combine ν K.toSubgroup hν u m x, hψ m]
      exact val_zpow_neg_add_mul c _ _ _)
    K (fun k x => by
      simp only [level_mul_mem (P := T.P) (K := K.toSubgroup) (μ := ν.comp T.projection) hν x
        k.2])

theorem forward_equivariant (c : ℂˣ) (ψ : T.M →* ℂˣ) (hψo : IsOpen (ψ.ker : Set T.M))
    (hψ : ∀ m, (ψ m : ℂ) = ((c ^ Multiplicative.toAdd (ν m) : ℂˣ) : ℂ) * ψ₀ m)
    (k : G) (hk : k ∈ K.toSubgroup) (f : χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)) :
    forward χ A ν K hν ψ₀ h₀ c ψ hψo hψ
        ((χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation k f) =
      (χ.normalizedInductionFunctor.obj (A.twist ψ hψo)).representation k
        (forward χ A ν K hν ψ₀ h₀ c ψ hψo hψ f) :=
  multiplier_equivariant χ _ _ _ _ _ _ K _ k hk f

theorem backward_equivariant (c : ℂˣ) (ψ : T.M →* ℂˣ) (hψo : IsOpen (ψ.ker : Set T.M))
    (hψ : ∀ m, (ψ m : ℂ) = ((c ^ Multiplicative.toAdd (ν m) : ℂˣ) : ℂ) * ψ₀ m)
    (k : G) (hk : k ∈ K.toSubgroup) (f : χ.normalizedInductionFunctor.obj (A.twist ψ hψo)) :
    backward χ A ν K hν ψ₀ h₀ c ψ hψo hψ
        ((χ.normalizedInductionFunctor.obj (A.twist ψ hψo)).representation k f) =
      (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation k
        (backward χ A ν K hν ψ₀ h₀ c ψ hψo hψ f) :=
  multiplier_equivariant χ _ _ _ _ _ _ K _ k hk f

/-- The identification of the `K`-fixed vectors of the normalized induction of the twist by
`ψ = c ^ ν * ψ₀` with those of the twist by `ψ₀`, by multiplication by `c ^ (-ℓ)`. -/
def transportEquiv (c : ℂˣ) (ψ : T.M →* ℂˣ) (hψo : IsOpen (ψ.ker : Set T.M))
    (hψ : ∀ m, (ψ m : ℂ) = ((c ^ Multiplicative.toAdd (ν m) : ℂˣ) : ℂ) * ψ₀ m) :
    fixedVectors (χ.normalizedInductionFunctor.obj (A.twist ψ hψo)).representation
        K.toSubgroup ≃ₗ[ℂ]
      fixedVectors (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation
        K.toSubgroup :=
  LinearEquiv.ofLinearMap
    (restrictFixed _ _ K.toSubgroup (backward χ A ν K hν ψ₀ h₀ c ψ hψo hψ)
      (backward_equivariant χ A ν K hν ψ₀ h₀ c ψ hψo hψ))
    (restrictFixed _ _ K.toSubgroup (forward χ A ν K hν ψ₀ h₀ c ψ hψo hψ)
      (forward_equivariant χ A ν K hν ψ₀ h₀ c ψ hψo hψ))
    (LinearMap.ext fun f => Subtype.ext (induced_ext χ fun x => by
      change ((c ^ (-level T.P K.toSubgroup (ν.comp T.projection) x) : ℂˣ) : ℂ) •
          (((c ^ level T.P K.toSubgroup (ν.comp T.projection) x : ℂˣ) : ℂ) •
            χ.eval T.halfModulus (A.twist ψ₀ h₀).representation
              (f : χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)) x) =
        χ.eval T.halfModulus (A.twist ψ₀ h₀).representation
          (f : χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)) x
      rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul]))
    (LinearMap.ext fun f => Subtype.ext (induced_ext χ fun x => by
      change ((c ^ level T.P K.toSubgroup (ν.comp T.projection) x : ℂˣ) : ℂ) •
          (((c ^ (-level T.P K.toSubgroup (ν.comp T.projection) x) : ℂˣ) : ℂ) •
            χ.eval T.halfModulus (A.twist ψ hψo).representation
              (f : χ.normalizedInductionFunctor.obj (A.twist ψ hψo)) x) =
        χ.eval T.halfModulus (A.twist ψ hψo).representation
          (f : χ.normalizedInductionFunctor.obj (A.twist ψ hψo)) x
      rw [smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_smul]))

/-- Multiplication by the indicator function of the set where the change of level under right
translation by `g` equals `n`. -/
def shiftIndicator (g : G) (n : ℤ) :
    χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀) →ₗ[ℂ]
      χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀) :=
  multiplier χ ψ₀ ψ₀ h₀ h₀
    (fun x => if shift T.P K.toSubgroup (ν.comp T.projection) g x = n then 1 else 0)
    (fun u m x => by
      have h : shift T.P K.toSubgroup (ν.comp T.projection) g ((u : G) * m * x) =
          shift T.P K.toSubgroup (ν.comp T.projection) g x :=
        shift_mul (μ := ν.comp T.projection) hν g (T.combine u m) x
      simp only [h]
      rw [mul_comm])
    (conjInf K g) (fun k x => by
      obtain ⟨hk₁, hk₂⟩ := mem_conjInf.mp k.2
      simp only [shift_mul_mem (P := T.P) (K := K.toSubgroup) (μ := ν.comp T.projection) hν g x
        hk₁ hk₂])

theorem backward_translate_forward (c : ℂˣ) (ψ : T.M →* ℂˣ) (hψo : IsOpen (ψ.ker : Set T.M))
    (hψ : ∀ m, (ψ m : ℂ) = ((c ^ Multiplicative.toAdd (ν m) : ℂˣ) : ℂ) * ψ₀ m) (g : G)
    (R : Finset ℤ) (hR : ∀ x, shift T.P K.toSubgroup (ν.comp T.projection) g x ∈ R)
    (f : χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)) :
    backward χ A ν K hν ψ₀ h₀ c ψ hψo hψ
        ((χ.normalizedInductionFunctor.obj (A.twist ψ hψo)).representation g
          (forward χ A ν K hν ψ₀ h₀ c ψ hψo hψ f)) =
      ∑ n ∈ R, ((c ^ n : ℂˣ) : ℂ) •
        shiftIndicator χ A ν K hν ψ₀ h₀ g n
          ((χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation g f) :=
  induced_ext χ fun x => by
    change ((c ^ (-level T.P K.toSubgroup (ν.comp T.projection) x) : ℂˣ) : ℂ) •
        (((c ^ level T.P K.toSubgroup (ν.comp T.projection) (x * g) : ℂˣ) : ℂ) •
          χ.eval T.halfModulus (A.twist ψ₀ h₀).representation f (x * g)) =
      evalAt χ (A.twist ψ₀ h₀) x (∑ n ∈ R, ((c ^ n : ℂˣ) : ℂ) •
        shiftIndicator χ A ν K hν ψ₀ h₀ g n
          ((χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation g f))
    rw [map_sum, Finset.sum_eq_single (shift T.P K.toSubgroup (ν.comp T.projection) g x)]
    · rw [map_smul]
      change _ = ((c ^ shift T.P K.toSubgroup (ν.comp T.projection) g x : ℂˣ) : ℂ) •
        ((if shift T.P K.toSubgroup (ν.comp T.projection) g x =
            shift T.P K.toSubgroup (ν.comp T.projection) g x then (1 : ℂ) else 0) •
          χ.eval T.halfModulus (A.twist ψ₀ h₀).representation f (x * g))
      rw [ite_eq_left rfl, one_smul, smul_smul, ← Units.val_mul, ← zpow_add]
      have hs : -level T.P K.toSubgroup (ν.comp T.projection) x +
          level T.P K.toSubgroup (ν.comp T.projection) (x * g) =
          shift T.P K.toSubgroup (ν.comp T.projection) g x := by
        simp only [shift]
        ring
      rw [hs]
    · intro n _ hn
      rw [map_smul]
      change ((c ^ n : ℂˣ) : ℂ) •
        ((if shift T.P K.toSubgroup (ν.comp T.projection) g x = n then (1 : ℂ) else 0) •
          χ.eval T.halfModulus (A.twist ψ₀ h₀).representation f (x * g)) = 0
      rw [ite_eq_right (Ne.symm hn), zero_smul, smul_zero]
    · intro h
      exact absurd (hR x) h

/-- After the identifications `transportEquiv`, the action of `g` followed by the `K`-average on
the `K`-fixed vectors of the normalized inductions of the twists by `ψ i = c i ^ ν * ψ₀` is a
Laurent family in `c`. -/
theorem isLaurent_transport_compressedAction [CompactSpace (Induction.LeftQuotient T.P)]
    {ι : Type uι} (c : ι → ℂˣ) (ψ : ι → T.M →* ℂˣ) (hψo : ∀ i, IsOpen ((ψ i).ker : Set T.M))
    (hψ : ∀ i m, (ψ i m : ℂ) = ((c i ^ Multiplicative.toAdd (ν m) : ℂˣ) : ℂ) * ψ₀ m)
    (hK : IsCompact (K : Set G)) (g : G)
    (v : fixedVectors (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation
      K.toSubgroup) :
    IsLaurent c (fun i => transportEquiv χ A ν K hν ψ₀ h₀ (c i) (ψ i) (hψo i) (hψ i)
      (Jacquet.compressedAction
        (χ.normalizedInductionFunctor.obj (A.twist (ψ i) (hψo i))).representation
        (χ.normalizedInductionFunctor.obj (A.twist (ψ i) (hψo i))).isSmooth K hK g
        ((transportEquiv χ A ν K hν ψ₀ h₀ (c i) (ψ i) (hψo i) (hψ i)).symm v))) := by
  classical
  obtain ⟨R, hR⟩ := exists_finset_shift T.P K (ν.comp T.projection) hν g
  refine isLaurent_of_eq_sum R id
    (fun n => (⟨Compact.averageMap
        (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation
        (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).isSmooth K hK
        (shiftIndicator χ A ν K hν ψ₀ h₀ g n
          ((χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation g v)),
      Compact.averageMap_mem_fixedVectors
        (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation
        (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).isSmooth K hK _⟩ :
        fixedVectors (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation
          K.toSubgroup)) (fun i => ?_)
  have key : backward χ A ν K hν ψ₀ h₀ (c i) (ψ i) (hψo i) (hψ i)
      (Compact.averageMap (χ.normalizedInductionFunctor.obj (A.twist (ψ i) (hψo i))).representation
        (χ.normalizedInductionFunctor.obj (A.twist (ψ i) (hψo i))).isSmooth K hK
        ((χ.normalizedInductionFunctor.obj (A.twist (ψ i) (hψo i))).representation g
          (forward χ A ν K hν ψ₀ h₀ (c i) (ψ i) (hψo i) (hψ i) v))) =
      ∑ n ∈ R, ((c i ^ n : ℂˣ) : ℂ) • Compact.averageMap
        (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation
        (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).isSmooth K hK
        (shiftIndicator χ A ν K hν ψ₀ h₀ g n
          ((χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).representation g v)) := by
    rw [averageMap_map_of_equivariant _ _ _
      (χ.normalizedInductionFunctor.obj (A.twist ψ₀ h₀)).isSmooth K hK _
      (backward_equivariant χ A ν K hν ψ₀ h₀ (c i) (ψ i) (hψo i) (hψ i)),
      backward_translate_forward χ A ν K hν ψ₀ h₀ (c i) (ψ i) (hψo i) (hψ i) g R hR, map_sum]
    simp only [map_smul]
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, id]
  exact key

end Transport

section Admissible

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

/-- The normalized induction of an admissible representation along a triple with compact
quotient `P \ G`, continuous projection `P → M` and trivial character on `P` is admissible. -/
theorem isAdmissible_normalizedInduction {T : Triple G}
    [CompactSpace (Induction.LeftQuotient T.P)] (hT : Continuous T.projection)
    (χ : Character T) (hχ : ∀ p, χ.inflation p = 1)
    (A : SmoothRep.{0, uG, uV} ℂ T.M) (hA : A.IsAdmissible) :
    (χ.normalizedInductionFunctor.obj A).IsAdmissible := by
  let τ := twist T.halfModulus A.representation
  have hτ : IsAdmissible τ := (isAdmissible_twist_iff T.halfModulus A.representation
    T.isOpen_ker_halfModulus).mpr hA
  have hρ : χ.inducingRepresentation A.representation = τ.comp T.projection := by
    ext p v
    rw [show χ.inducingRepresentation A.representation p v =
      (χ.inflation p * (T.halfModulus (T.projection p) : ℂ) : ℂ) •
        A.representation (T.projection p) v from rfl]
    simp only [hχ p, Units.val_one, one_mul]
    rfl
  have hadm : IsAdmissible (χ.inducingRepresentation A.representation) := by
    rw [hρ]
    refine ⟨isSmooth_comp T.projection hT hτ.1, ?_⟩
    intro K
    have hsection : Continuous T.sectionM := continuous_subtype_val.subtype_mk _
    let L := K.comap T.sectionM hsection
    have hle : fixedVectors (τ.comp T.projection) K.toSubgroup ≤
        fixedVectors τ L.toSubgroup := by
      intro v hv m
      have he := hv (⟨T.sectionM m.val, m.property⟩ : K)
      change τ (T.projection (T.sectionM m.val)) v = v at he
      change τ m.val v = v
      simpa only [T.projection_sectionM] using he
    let : Module.Finite ℂ (fixedVectors τ L.toSubgroup) := hτ.2 L
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Induction.smoothInduced_isAdmissible_of_compactSpace T.P _ hadm

end Admissible

section Specialization

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [IsTopologicalGroup G]

/-- Specialization of intertwiners on `K`-fixed vectors in unramified families of normalized
inductions along two triples with compact quotients. If for infinitely many `i` some intertwiner
between the inductions of the twists by `ψ₁ i` and `ψ₂ i` is nonzero on a `K`-fixed vector, then
for every `i` some nonzero linear map between the `K`-fixed vectors commutes with all the
operators `v ↦ e_K (g v)`. -/
theorem exists_ne_zero_commuting_of_infinite {T₁ T₂ : Triple G}
    [CompactSpace (Induction.LeftQuotient T₁.P)] [CompactSpace (Induction.LeftQuotient T₂.P)]
    (χ₁ : Character T₁) (χ₂ : Character T₂)
    (A₁ : SmoothRep.{0, uG, uV} ℂ T₁.M) (A₂ : SmoothRep.{0, uG, uV} ℂ T₂.M)
    (ν₁ : T₁.M →* Multiplicative ℤ) (ν₂ : T₂.M →* Multiplicative ℤ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hν₁ : ∀ (x : G) (p : T₁.P), x⁻¹ * (p : G) * x ∈ K.toSubgroup → ν₁ (T₁.projection p) = 1)
    (hν₂ : ∀ (x : G) (p : T₂.P), x⁻¹ * (p : G) * x ∈ K.toSubgroup → ν₂ (T₂.projection p) = 1)
    (ψ₀₁ : T₁.M →* ℂˣ) (h₀₁ : IsOpen (ψ₀₁.ker : Set T₁.M))
    (ψ₀₂ : T₂.M →* ℂˣ) (h₀₂ : IsOpen (ψ₀₂.ker : Set T₂.M))
    [FiniteDimensional ℂ (fixedVectors
      (χ₁.normalizedInductionFunctor.obj (A₁.twist ψ₀₁ h₀₁)).representation K.toSubgroup)]
    [FiniteDimensional ℂ (fixedVectors
      (χ₂.normalizedInductionFunctor.obj (A₂.twist ψ₀₂ h₀₂)).representation K.toSubgroup)]
    {ι : Type uι} (c : ι → ℂˣ) (hc : Function.Injective c)
    (ψ₁ : ι → T₁.M →* ℂˣ) (hψo₁ : ∀ i, IsOpen ((ψ₁ i).ker : Set T₁.M))
    (hψ₁ : ∀ i m, (ψ₁ i m : ℂ) = ((c i ^ Multiplicative.toAdd (ν₁ m) : ℂˣ) : ℂ) * ψ₀₁ m)
    (ψ₂ : ι → T₂.M →* ℂˣ) (hψo₂ : ∀ i, IsOpen ((ψ₂ i).ker : Set T₂.M))
    (hψ₂ : ∀ i m, (ψ₂ i m : ℂ) = ((c i ^ Multiplicative.toAdd (ν₂ m) : ℂˣ) : ℂ) * ψ₀₂ m)
    (h : {i | ∃ (f : (χ₁.normalizedInductionFunctor.obj
            (A₁.twist (ψ₁ i) (hψo₁ i))).representation.IntertwiningMap
          (χ₂.normalizedInductionFunctor.obj (A₂.twist (ψ₂ i) (hψo₂ i))).representation)
        (v : fixedVectors (χ₁.normalizedInductionFunctor.obj
          (A₁.twist (ψ₁ i) (hψo₁ i))).representation K.toSubgroup), f v ≠ 0}.Infinite)
    (i : ι) :
    ∃ T : fixedVectors (χ₁.normalizedInductionFunctor.obj
          (A₁.twist (ψ₁ i) (hψo₁ i))).representation K.toSubgroup →ₗ[ℂ]
        fixedVectors (χ₂.normalizedInductionFunctor.obj
          (A₂.twist (ψ₂ i) (hψo₂ i))).representation K.toSubgroup,
      T ≠ 0 ∧ ∀ g : G,
        T ∘ₗ Jacquet.compressedAction
            (χ₁.normalizedInductionFunctor.obj (A₁.twist (ψ₁ i) (hψo₁ i))).representation
            (χ₁.normalizedInductionFunctor.obj (A₁.twist (ψ₁ i) (hψo₁ i))).isSmooth K hK g =
          Jacquet.compressedAction
            (χ₂.normalizedInductionFunctor.obj (A₂.twist (ψ₂ i) (hψo₂ i))).representation
            (χ₂.normalizedInductionFunctor.obj (A₂.twist (ψ₂ i) (hψo₂ i))).isSmooth K hK g ∘ₗ
            T := by
  refine exists_ne_zero_commuting_of_equiv
    (fun j => transportEquiv χ₁ A₁ ν₁ K hν₁ ψ₀₁ h₀₁ (c j) (ψ₁ j) (hψo₁ j) (hψ₁ j))
    (fun j => transportEquiv χ₂ A₂ ν₂ K hν₂ ψ₀₂ h₀₂ (c j) (ψ₂ j) (hψo₂ j) (hψ₂ j))
    (fun g j => Jacquet.compressedAction
      (χ₁.normalizedInductionFunctor.obj (A₁.twist (ψ₁ j) (hψo₁ j))).representation
      (χ₁.normalizedInductionFunctor.obj (A₁.twist (ψ₁ j) (hψo₁ j))).isSmooth K hK g)
    (fun g j => Jacquet.compressedAction
      (χ₂.normalizedInductionFunctor.obj (A₂.twist (ψ₂ j) (hψo₂ j))).representation
      (χ₂.normalizedInductionFunctor.obj (A₂.twist (ψ₂ j) (hψo₂ j))).isSmooth K hK g)
    (fun g v => isLaurent_transport_compressedAction χ₁ A₁ ν₁ K hν₁ ψ₀₁ h₀₁ c ψ₁ hψo₁ hψ₁ hK g v)
    (fun g w => isLaurent_transport_compressedAction χ₂ A₂ ν₂ K hν₂ ψ₀₂ h₀₂ c ψ₂ hψo₂ hψ₂ hK g w)
    hc (Set.Infinite.mono (fun j hj => ?_) h) i
  obtain ⟨f, v, hfv⟩ := hj
  refine ⟨fixedVectorsMap f K.toSubgroup, fun h0 => hfv ?_, fun g =>
    Jacquet.compressedAction_natural _ _ _ _ K hK g f⟩
  exact congrArg Subtype.val (LinearMap.congr_fun h0 v)

end Specialization

end Langlands.ClosedSemidirect.LaurentTwist
