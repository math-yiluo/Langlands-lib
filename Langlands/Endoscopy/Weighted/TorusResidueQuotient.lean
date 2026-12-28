import Langlands.Endoscopy.Weighted.TameFrobeniusExponent
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The lattice quotient for residue characters -/

noncomputable section
open Additive
open scoped nonZeroDivisors

namespace Langlands.Endoscopy.Weighted.TorusIndex

variable {Γ X : Type*} [Group Γ] [AddCommGroup X] (ρ : Γ →* Module.End ℤ X)
  (I : Subgroup Γ) (φ : Γ) (q : ℕ)

/-- Impose inertia coinvariants and arithmetic Frobenius acting by `q`. -/
def relations : Submodule ℤ X :=
  Submodule.span ℤ {d | (∃ i ∈ I, ∃ x, d = ρ i x - x) ∨ ∃ x, d = ρ φ x - q • x}

abbrev ResidueQuotient := X ⧸ relations ρ I φ q

theorem mk_inertia {i : Γ} (hi : i ∈ I) (x : X) :
    (relations ρ I φ q).mkQ (ρ i x) = (relations ρ I φ q).mkQ x := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span (Or.inl ⟨i,hi,x,rfl⟩)

theorem mk_frobenius (x : X) :
    (relations ρ I φ q).mkQ (ρ φ x) = q • (relations ρ I φ q).mkQ x := by
  rw [← map_nsmul, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span (Or.inr ⟨x,rfl⟩)

theorem mk_pow (m : ℕ) (x : X) :
    (relations ρ I φ q).mkQ (ρ (φ ^ m) x) = q ^ m • (relations ρ I φ q).mkQ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, mk_frobenius, ih, smul_smul, pow_succ']

variable (k : Type*) [Field k] [Finite k]
local notation "κ" => AlgebraicClosure k
local notation "Q" => ResidueQuotient ρ I φ (Nat.card k)
local notation "R" => relations ρ I φ (Nat.card k)

theorem killed {m : ℕ} (hm : 0 < m) (h : ∀ x, ρ (φ ^ m) x = x) (z : Q) :
    (frobeniusIndex k m hm).val • z = 0 := by
  obtain ⟨x,rfl⟩ := (R).mkQ_surjective z
  have he := mk_pow ρ I φ (Nat.card k) m x
  rw [h] at he
  rw [frobeniusIndex_val, ← natCast_zsmul, Nat.cast_sub (Nat.one_le_pow _ _ (one_lt_natCard k).le),
    Nat.cast_one, sub_smul, natCast_zsmul, one_smul, ← he, sub_self]

/-- Residue characters on the lattice specified by the two relations. -/
def residueCharacters : Set (X → κˣ) :=
  {f | (∀ x y, f (x + y) = f x * f y) ∧ (∀ i ∈ I, ∀ x, f (ρ i x) = f x) ∧
    ∀ x, f (ρ φ x) = f x ^ Nat.card k}

def pull (f : Q →+ Additive κˣ) : residueCharacters ρ I φ k :=
  ⟨fun x => (f ((R).mkQ x)).toMul, by
    refine ⟨fun x y => ?_, fun i hi x => ?_, fun x => ?_⟩
    all_goals dsimp only
    · rw [map_add, map_add, toMul_add]
    · rw [mk_inertia ρ I φ _ hi]
    · rw [mk_frobenius, map_nsmul, toMul_nsmul]⟩

omit [Finite k] in
theorem pull_bijective : Function.Bijective (pull ρ I φ k) := by
  constructor
  · intro f g he
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x,rfl⟩ := (R).mkQ_surjective z
    exact toMul.injective (congrFun (congrArg Subtype.val he) x)
  · rintro ⟨f,hadd,hi,hφ⟩
    let a : X →+ Additive κˣ := AddMonoidHom.mk' (fun x => ofMul (f x))
      fun x y => congrArg ofMul (hadd x y)
    let b := a.toIntLinearMap
    have hb : R ≤ LinearMap.ker b := by
      apply Submodule.span_le.mpr
      rintro _ (⟨i,hi',x,rfl⟩ | ⟨x,rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact congrArg ofMul (hi i hi' x)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, map_nsmul]
        change ofMul (f (ρ φ x)) = Nat.card k • ofMul (f x)
        rw [hφ, ofMul_pow]
    exact ⟨((R).liftQ b hb).toAddMonoidHom, Subtype.ext rfl⟩

theorem character_bound {m : ℕ} (hm : 0 < m) (h : ∀ x, ρ (φ ^ m) x = x)
    (f : residueCharacters ρ I φ k) (x : X) : f.val x ^ (frobeniusIndex k m hm).val = 1 := by
  obtain ⟨g,rfl⟩ := (pull_bijective ρ I φ k).surjective f
  change (g ((R).mkQ x)).toMul ^ _ = _
  rw [← toMul_nsmul, ← map_nsmul, killed ρ I φ k hm h, map_zero, toMul_zero]

variable [Module.Finite ℤ X]

theorem finite_quotient {m : ℕ} (hm : 0 < m) (h : ∀ x, ρ (φ ^ m) x = x) : Finite Q := by
  let n := frobeniusIndex k m hm
  apply Module.finite_of_fg_torsion
  intro z
  refine ⟨⟨(n.val : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast n.prop.1.ne')⟩, ?_⟩
  change (n.val : ℤ) • z = 0
  rw [natCast_zsmul]
  exact killed ρ I φ k hm h z

/-- The dual group has the order of the lattice quotient, including torsion. -/
theorem residueCharacters_card {m : ℕ} (hm : 0 < m) (h : ∀ x, ρ (φ ^ m) x = x) :
    Nat.card (residueCharacters ρ I φ k) = Nat.card Q := by
  let n := frobeniusIndex k m hm
  have := finite_quotient ρ I φ k hm h
  have : NeZero n.val := ⟨n.prop.1.ne'⟩
  have hn : NeZero (n.val : k) := ⟨fun he => n.prop.2 (ringChar.dvd he)⟩
  have hd : Monoid.exponent (Multiplicative Q) ∣ n.val := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro x
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    exact killed ρ I φ k hm h _
  have : HasEnoughRootsOfUnity κ (Monoid.exponent (Multiplicative Q)) :=
    HasEnoughRootsOfUnity.of_dvd κ hd
  calc
    _ = Nat.card (Q →+ Additive κˣ) :=
      Nat.card_congr (Equiv.ofBijective _ (pull_bijective ρ I φ k)).symm
    _ = Nat.card (Multiplicative Q →* κˣ) := Nat.card_congr AddMonoidHom.toMultiplicativeLeft
    _ = Nat.card (Multiplicative Q) :=
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative Q) κ
    _ = Nat.card Q := Nat.card_congr Multiplicative.toAdd

end Langlands.Endoscopy.Weighted.TorusIndex
