import Langlands.Endoscopy.Rigid.Global.ThetaSurjectivityStatement
import Langlands.Endoscopy.Rigid.Global.TateLatticeH2Statement
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # A resolution of the character group by a lattice with permutation kernel -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Theta

open Multiplicative
open scoped Classical

universe u v

abbrev Col (A : Type*) := Fin (Nat.card A)

/-- The character lattice between the regular lattice and its multiple by `n`. -/
structure Presentation (Q K : Type u) (A : Type v) (n : ℕ) (X : Type u)
    [Group Q] [Field K] [CommGroup A] [AddCommGroup X] [DistribMulAction Q X] where
  coord : X →+ (Q → Col A → ℤ)
  inj : Function.Injective coord
  shift : ∀ q x r j, coord (q • x) r j = coord x (q⁻¹ * r) j
  char : Multiplicative X →* (A →* Kˣ)
  onto : Function.Surjective char
  ker : ∀ x, char (ofAdd x) = 1 ↔ ∀ q j, (n : ℤ) ∣ coord x q j
  β : Q → Col A → X
  entry : ∀ q j r k, coord (β q j) r k = if q = r then (if j = k then (n : ℤ) else 0) else 0

variable {Q K : Type u} {A : Type v} {n : ℕ} {X : Type u}
  [Group Q] [Field K] [CommGroup A] [AddCommGroup X] [DistribMulAction Q X]

namespace Presentation

variable (R : Presentation Q K A n X)

theorem smul_β (g q : Q) (j : Col A) : g • R.β q j = R.β (g * q) j := by
  apply R.inj
  funext r k
  rw [R.shift, R.entry, R.entry, eq_inv_mul_iff_mul_eq]

theorem char_β (q : Q) (j : Col A) : R.char (ofAdd (R.β q j)) = 1 := by
  apply (R.ker _).mpr
  intro r k
  rw [R.entry]
  split_ifs <;> simp

variable [Fintype Q]

theorem coord_sum (a : Q → Col A → ℤ) (r : Q) (k : Col A) :
    R.coord (∑ q, ∑ j, a q j • R.β q j) r k = n * a r k := by
  simp [map_sum, Finset.sum_apply, R.entry, zsmul_eq_mul, mul_ite,
    mul_comm]

theorem expansion (x : X) : ∑ q, ∑ j, R.coord x q j • R.β q j = n • x := by
  apply R.inj
  funext r k
  rw [R.coord_sum, map_nsmul]
  simp [Pi.smul_apply]

theorem ker_le (f : Multiplicative X →* Kˣ) (hf : ∀ q j, f (ofAdd (R.β q j)) = 1) :
    R.char.ker ≤ f.ker := by
  intro x hx
  let y := x.toAdd
  have h : R.char (ofAdd y) = 1 := hx
  choose a ha using (R.ker y).mp h
  have e : y = ∑ q, ∑ j, a q j • R.β q j := R.inj (by
    funext r k
    rw [R.coord_sum, ha r k])
  change f (ofAdd y) = 1
  rw [e]
  simp [ofAdd_sum, map_prod, ofAdd_zsmul, hf]

section
variable [Finite A] [HasEnoughRootsOfUnity K (Monoid.exponent A)]

/-- A multiplicative functional on the lattice trivial on the permutation kernel
comes from evaluation at an element of the finite group. -/
theorem descends (f : Multiplicative X →* Kˣ) (hf : ∀ q j, f (ofAdd (R.β q j)) = 1) :
    ∃ a : A, ∀ x : X, R.char (ofAdd x) a = f (ofAdd x) := by
  let g := R.char.liftOfSurjective R.onto ⟨f, R.ker_le f hf⟩
  refine ⟨CommGroup.monoidHomMonoidHomEquiv A K g, fun x => ?_⟩
  rw [CommGroup.apply_monoidHomMonoidHomEquiv]
  exact R.char.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv R.onto)
    ⟨f, R.ker_le f hf⟩ _

omit [Fintype Q] in
theorem separates {a b : A} (h : ∀ x : X, R.char (ofAdd x) a = R.char (ofAdd x) b) :
    a = b := by
  apply (CommGroup.forall_apply_eq_apply_iff A (M := K)).mp
  intro χ
  obtain ⟨x, rfl⟩ := R.onto χ
  exact h x.toAdd

end
end Presentation

section Construction
variable [Finite A] [Fintype Q] [NeZero n] [HasEnoughRootsOfUnity K n]

/-- The quotient acts on the characters. The lattice is cut out by imposing the
character relations on each translated row modulo `n`. -/
theorem exists_presentation (ρ : Q →* MulAut (A →* Kˣ)) (hn : ∀ a : A, a ^ n = 1) :
    ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : DistribMulAction Q Y),
      Module.Free ℤ Y ∧ Module.Finite ℤ Y ∧
      ∃ R : Presentation Q K A n Y, ∀ q y, R.char (ofAdd (q • y)) = ρ q (R.char (ofAdd y)) := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  let ζ : Kˣ := hz.toRootsOfUnity.val
  have hζ : IsPrimitiveRoot ζ n := IsPrimitiveRoot.coe_units_iff.mp hz
  let e : Col A ≃ A := (Finite.equivFin A).symm
  let row (x : Q → Col A → ℤ) (χ : A →* Kˣ) := ∀ q j, ζ ^ x q j = ρ q⁻¹ χ (e j)
  have row_zero : row 0 1 := by simp [row]
  have row_add {x y χ ψ} (hx : row x χ) (hy : row y ψ) : row (x + y) (χ * ψ) := by
    intro q j
    simp [zpow_add, hx q j, hy q j]
  have uniq {x χ ψ} (hx : row x χ) (hy : row x ψ) : χ = ψ := by
    ext a : 1
    obtain ⟨j, rfl⟩ := e.surjective a
    simpa using (hx 1 j).symm.trans (hy 1 j)
  let B : Submodule ℤ (Q → Col A → ℤ) := {
    carrier := {x | ∃ χ, row x χ}
    zero_mem' := ⟨1, row_zero⟩
    add_mem' := by
      rintro x y ⟨χ, hx⟩ ⟨ψ, hy⟩
      exact ⟨_, row_add hx hy⟩
    smul_mem' := by
      rintro m x ⟨χ, hx⟩
      refine ⟨χ ^ m, fun q j => ?_⟩
      change ζ ^ (m * x q j) = _
      rw [mul_comm, zpow_mul, hx q j]
      exact (MonoidHom.zpow_apply _ m (e j)).symm.trans
        (congrArg (fun f : A →* Kˣ => f (e j)) (map_zpow (ρ q⁻¹) χ m).symm) }
  let ch (x : B) := x.property.choose
  have spec (x : B) : row x.val (ch x) := x.property.choose_spec
  let act (g : Q) (x : B) : B := ⟨fun q => x.val (g⁻¹ * q), ρ g (ch x), by
    intro q j
    simpa [mul_inv_rev, map_mul] using spec x (g⁻¹ * q) j⟩
  let : DistribMulAction Q B := {
    smul := act
    one_smul := by intro x; apply Subtype.ext; funext r; change x.val ((1 : Q)⁻¹ * r) = x.val r; simp
    mul_smul := by
      intro g h x
      apply Subtype.ext
      funext r
      change x.val ((g * h)⁻¹ * r) = x.val (h⁻¹ * (g⁻¹ * r))
      simp [mul_assoc]
    smul_add := by intros; rfl
    smul_zero := by intros; rfl }
  let c : Multiplicative B →* (A →* Kˣ) := {
    toFun := fun x => ch x.toAdd
    map_one' := uniq (spec 0) row_zero
    map_mul' := fun x y => uniq (spec (x.toAdd + y.toAdd)) (row_add (spec _) (spec _)) }
  have trivial (x : Q → Col A → ℤ) : row x 1 ↔ ∀ q j, (n : ℤ) ∣ x q j := by
    simp [row, hζ.zpow_eq_one_iff_dvd]
  let b (q : Q) (j : Col A) (r : Q) (k : Col A) :=
    if q = r then (if j = k then (n : ℤ) else 0) else 0
  let β (q : Q) (j : Col A) : B := ⟨b q j, 1, (trivial _).mpr (by
    intro r k; unfold b; split_ifs <;> simp)⟩
  have onto : Function.Surjective c := by
    intro χ
    have hv (q : Q) (j : Col A) : ∃ m : ℤ, ζ ^ m = ρ q⁻¹ χ (e j) := by
      rw [← Subgroup.mem_zpowers_iff, hζ.zpowers_eq, mem_rootsOfUnity, ← map_pow, hn, map_one]
    choose y hy using hv
    exact ⟨ofAdd (⟨y, χ, hy⟩ : B), uniq (spec _) hy⟩
  have ker (x : B) : c (ofAdd x) = 1 ↔ ∀ q j, (n : ℤ) ∣ x.val q j := by
    rw [← trivial]
    change ch x = 1 ↔ _
    exact ⟨fun h => h ▸ spec x, uniq (spec x)⟩
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨B.subtype.toAddMonoidHom, Subtype.val_injective, fun _ _ _ _ => rfl,
      c, onto, ker, β, fun _ _ _ _ => rfl⟩, ?_⟩
  intro q y
  change ch (act q y) = ρ q (ch y)
  apply uniq (spec (act q y))
  intro r j
  simpa [act, mul_inv_rev, map_mul] using spec y (q⁻¹ * r) j

end Construction
end Langlands.Endoscopy.Rigid.Global.Theta
