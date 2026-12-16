import Langlands.Endoscopy.Real.RealTorusCentralizerStatement
import Langlands.Endoscopy.Real.RankOneFibreStatement

/-! # Character extensions on the compact elliptic torus -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil Parameter SemidirectProduct Langlands.RealReductive

/-- Real points of the product of norm-one tori. -/
abbrev CompactElliptic (m : ℕ) := Half m → Circle

variable {m : ℕ}

/-- The norm on points over the complex numbers in the coordinate for which
conjugation acts by conjugate inversion. -/
def ellipticNorm (z : Half m → ComplexWeil) : CompactElliptic m := fun i =>
  ⟨((z i / star (z i) : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [Units.val_div_eq_div_val, Units.coe_star, norm_div, norm_star, div_self]
    exact norm_ne_zero_iff.mpr (z i).ne_zero)⟩

theorem ellipticNorm_surjective (m : ℕ) : Function.Surjective (ellipticNorm (m := m)) := by
  intro t
  let u (i : Half m) := Circle.exp (Complex.arg (t i) / 2)
  refine ⟨fun i => Circle.toUnits (u i), ?_⟩
  funext i
  have hs : star (Circle.toUnits (u i)) = (Circle.toUnits (u i))⁻¹ := by
    apply Units.ext
    rw [Units.coe_star]
    exact (Circle.coe_inv_eq_conj (u i)).symm
  have hu : u i ^ 2 = t i := by
    unfold u
    rw [← Circle.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    apply Circle.ext
    simpa only [Circle.coe_exp, Circle.norm_coe, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (t i : ℂ)
  apply Circle.ext
  change ((Circle.toUnits (u i) / star (Circle.toUnits (u i)) : ℂˣ) : ℂ) = (t i : ℂ)
  rw [hs, div_inv_eq_mul, ← sq, ← map_pow, hu]
  rfl

/-- The character of the real points with integral exponents `b`. -/
def ellipticCharacter (b : Half m → ℕ) : CompactElliptic m →ₜ* ℂˣ where
  toFun t := ∏ i, Circle.toUnits (t i) ^ b i
  map_one' := by simp
  map_mul' t u := by simp only [Pi.mul_apply, map_mul, mul_pow, Finset.prod_mul_distrib]
  continuous_toFun := by
    have hc : Continuous Circle.toUnits :=
      Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
    exact continuous_finsetProd _ fun i _ => (hc.comp (continuous_apply i)).pow _

theorem ellipticCharacter_pullback (b : Half m → ℕ) (z : Half m → ComplexWeil) :
    ellipticCharacter b (ellipticNorm z) = ∏ i, (ellipticSection b (ofComplex (z i))).left i := by
  change (∏ i, Circle.toUnits (ellipticNorm z i) ^ b i) = _
  apply Finset.prod_congr rfl
  intro i _
  have e : Circle.toUnits (ellipticNorm z i) = z i / star (z i) := Units.ext rfl
  exact congrArg (· ^ b i) e

theorem ellipticCharacter_unique (b : Half m → ℕ) (ξ : CompactElliptic m →ₜ* ℂˣ)
    (h : ∀ z, ξ (ellipticNorm z) = ∏ i, (ellipticSection b (ofComplex (z i))).left i) :
    ξ = ellipticCharacter b := by
  ext t : 1
  obtain ⟨z, rfl⟩ := ellipticNorm_surjective m t
  exact (h z).trans (ellipticCharacter_pullback b z).symm

theorem ellipticCharacter_restore {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (t : CompactElliptic m) :
    ellipticCharacter (stableWeight k - torusRho m) t * ellipticCharacter (torusRho m) t =
      ellipticCharacter (stableWeight k) t := by
  change (∏ i, Circle.toUnits (t i) ^ (stableWeight k - torusRho m) i) *
    (∏ i, Circle.toUnits (t i) ^ torusRho m i) = ∏ i, Circle.toUnits (t i) ^ stableWeight k i
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Pi.sub_apply, Nat.sub_add_cancel (torusRho_le ha hp i)]

/-- The outer involution acts by inversion of the last coordinate. -/
def compactReflection (m : ℕ) : MulAut (CompactElliptic m) where
  toFun t i := match i with | some j => t (some j) | none => (t none)⁻¹
  invFun t i := match i with | some j => t (some j) | none => (t none)⁻¹
  left_inv t := by funext i; cases i <;> simp
  right_inv t := by funext i; cases i <;> simp
  map_mul' t u := by funext i; cases i <;> simp [mul_comm]

def compactOuter (m : ℕ) : ℤˣ →* MulAut (CompactElliptic m) where
  toFun a := if a = 1 then 1 else compactReflection m
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp
    apply MulEquiv.ext
    intro t
    funext i
    cases i <;> simp [compactReflection]

theorem ellipticCharacter_invariant (b : Half m → ℕ) (hb : b none = 0)
    (a : ℤˣ) (t : CompactElliptic m) :
    ellipticCharacter b (compactOuter m a t) = ellipticCharacter b t := by
  change (∏ i, Circle.toUnits (compactOuter m a t i) ^ b i) =
    ∏ i, Circle.toUnits (t i) ^ b i
  apply Finset.prod_congr rfl
  intro i _
  cases i with
  | none => simp [hb]
  | some j =>
    change Circle.toUnits ((if a = 1 then (1 : MulAut (CompactElliptic m))
      else compactReflection m) t (some j)) ^ b (some j) = _
    split <;> rfl

/-- All continuous character extensions of the specified compact character. -/
def EllipticExtension (b : Half m → ℕ) :=
  {P : (CompactElliptic m ⋊[compactOuter m] ℤˣ) →ₜ* ℂˣ //
    ∀ t, P (inl t) = ellipticCharacter b t}

variable {b : Half m → ℕ}

def EllipticExtension.component (P : EllipticExtension b) : ℤˣ →* ℂˣ :=
  P.val.toMonoidHom.comp inr

theorem EllipticExtension.evaluate (P : EllipticExtension b) (t : CompactElliptic m) (a : ℤˣ) :
    P.val ⟨t, a⟩ = ellipticCharacter b t * P.component a := by
  rw [mk_eq_inl_mul_inr, map_mul, P.property]
  rfl

/-- The inverse reads off the action of the canonical component subgroup. -/
def ellipticExtensions (b : Half m → ℕ) (hb : b none = 0) :
    (ℤˣ →* ℂˣ) ≃ EllipticExtension b where
  toFun ν := ⟨extendLine (compactOuter m) (ellipticCharacter b) (ellipticCharacter_invariant b hb) ν,
    fun t => by
      change ellipticCharacter b t * ν 1 = _
      rw [map_one, mul_one]⟩
  invFun P := P.component
  left_inv ν := by
    apply MonoidHom.ext
    intro a
    change ellipticCharacter b 1 * ν a = _
    rw [map_one, one_mul]
  right_inv P := by
    apply Subtype.ext
    ext x : 1
    exact (P.evaluate x.left x.right).symm

/-- Restore the half sum by preserving the action of the components. -/
def restoreElliptic (k : Fin m → ℕ) :
    EllipticExtension (stableWeight k - torusRho m) ≃ EllipticExtension (stableWeight k) :=
  (ellipticExtensions _ rfl).symm.trans (ellipticExtensions _ rfl)

theorem restoreElliptic_apply {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (P : EllipticExtension (stableWeight k - torusRho m)) (t : CompactElliptic m) (a : ℤˣ) :
    (restoreElliptic k P).val ⟨t, a⟩ =
      P.val ⟨t, a⟩ * ellipticCharacter (torusRho m) t := by
  change ellipticCharacter (stableWeight k) t * P.component a = _
  rw [P.evaluate, mul_right_comm, ellipticCharacter_restore ha hp]

variable {C : Type*} [Group C] {q : C →* ℤˣ} {k : Fin m → ℕ}

/-- Character identity on opposite components for the trivial kernel label.
The right side is evaluated on complex points before taking the norm. -/
def MatchesElliptic (q : C →* ℤˣ) (k : Fin m → ℕ)
    (E : ComponentExtension q 1 ≃ EllipticExtension (stableWeight k - torusRho m)) : Prop :=
  ∀ ρ s (z : Half m → ComplexWeil),
    ρ.val s * (E ρ).val ⟨ellipticNorm z, (q s)⁻¹⟩ =
      ∏ i, (shiftedSection k (ofComplex (z i))).left i

/-- The norm identity determines a unique equivalence, including on the outer coset. -/
def RealEllipticCharacterStatement : Prop :=
  ∀ {C : Type*} [Group C] (q : C →* ℤˣ), Function.Surjective q →
    ∀ {m : ℕ} (k : Fin m → ℕ),
      ∃! E : ComponentExtension q 1 ≃ EllipticExtension (stableWeight k - torusRho m),
        MatchesElliptic q k E

variable {E : ComponentExtension q 1 ≃ EllipticExtension (stableWeight k - torusRho m)}

theorem MatchesElliptic.component (h : MatchesElliptic q k E)
    (ρ : ComponentExtension q 1) (s : C) : (E ρ).component (q s) = ρ.val s := by
  have he := h ρ s 1
  change ρ.val s * (E ρ).val ⟨ellipticNorm 1, (q s)⁻¹⟩ =
    ∏ i, (ellipticSection (stableWeight k - torusRho m) (ofComplex ((1 : Half m → ComplexWeil) i))).left i at he
  rw [← ellipticCharacter_pullback, EllipticExtension.evaluate, map_inv, mul_comm
    (ellipticCharacter _ _), ← mul_assoc, mul_eq_right, mul_inv_eq_one] at he
  exact he.symm

theorem MatchesElliptic.twist (h : MatchesElliptic q k E) (hq : Function.Surjective q)
    (ρ : ComponentExtension q 1) (ν : ℤˣ →* ℂˣ) (t : CompactElliptic m) (a : ℤˣ) :
    (E (ρ.twist ν)).val ⟨t, a⟩ = (E ρ).val ⟨t, a⟩ * ν a := by
  obtain ⟨s, rfl⟩ := hq a
  rw [EllipticExtension.evaluate, EllipticExtension.evaluate, h.component, h.component]
  change _ * (ν (q s) * ρ.val s) = _
  rw [mul_comm (ν _), mul_assoc]

theorem MatchesElliptic.restored (h : MatchesElliptic q k E)
    (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (ρ : ComponentExtension q 1)
    (s : C) (t : CompactElliptic m) :
    ρ.val s * (restoreElliptic k (E ρ)).val ⟨t, (q s)⁻¹⟩ =
      ellipticCharacter (stableWeight k) t := by
  rw [restoreElliptic_apply ha hp, EllipticExtension.evaluate, map_inv, h.component,
    mul_right_comm (ellipticCharacter _ _), ellipticCharacter_restore ha hp,
    mul_comm (ellipticCharacter _ _), ← mul_assoc, mul_inv_cancel, one_mul]

/-- The pair signs in the torus centralizer are precisely the kernel. -/
theorem RealEllipticCharacterStatement.torus (h : RealEllipticCharacterStatement.{0})
    (k : Fin m → ℕ) :
    ∃! E : ComponentExtension (MonoidHom.snd (PairSigns m) ℤˣ) 1 ≃
      EllipticExtension (stableWeight k - torusRho m),
      MatchesElliptic (MonoidHom.snd (PairSigns m) ℤˣ) k E :=
  h _ (fun a => ⟨(1, a), rfl⟩) k

variable {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {f : EllipticLift m χ}
  {hf : IsEllipticLift f} {he : EllipticEquivariant f} {g : dual m}

theorem HasTorusCentralizer.component_surjective (h : HasTorusCentralizer φ hf he g) :
    Function.Surjective (parameterComponent φ.toFull) := by
  obtain ⟨e, h⟩ := h
  exact fun a => ⟨e (1, a), (h (1, a)).2⟩

/-- The matching for a stable parameter with finite dual centralizer at the
weights of a torus factorization. -/
theorem RealEllipticCharacterStatement.of_stable (h : RealEllipticCharacterStatement.{0})
    (htc : RealTorusCentralizerStatement) (hl : RealTorusLiftStatement)
    (ht : RealTorusStatement) (hsign : RealDiscreteDiscriminantStatement)
    (hb : OrthogonalBlockExistenceStatement.{0}) (hc : CommutingSemisimplicityStatement.{0,0,0})
    (ho : RealOddBlocksStatement.{0}) (hd : OrthogonalBlockCentralizerStatement.{0,0})
    (φ : OrthogonalSection m χ) (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) :
    ∃ (f : EllipticLift m χ) (k : Fin m → ℕ) (g : dual m) (hu : IsEllipticLift f)
      (he : EllipticEquivariant f), Function.Injective f ∧ StrictAnti k ∧ (∀ i, 0 < k i) ∧
      (∀ w, inl g * φ.val w = f (shiftedSection k w) * inl g) ∧
      HasTorusCentralizer φ hu he g ∧
      ∃! E : ComponentExtension (parameterComponent φ.toFull) 1 ≃
        EllipticExtension (stableWeight k - torusRho m),
        MatchesElliptic (parameterComponent φ.toFull) k E := by
  obtain ⟨f, k, g, hu, he, hi, ha, hp, hg, hcen⟩ :=
    htc.of_stable hl ht hsign hb hc ho hd φ hφ hfin hs
  exact ⟨f, k, g, hu, he, hi, ha, hp, hg, hcen, h _ hcen.component_surjective k⟩

end Langlands.Endoscopy.Real
