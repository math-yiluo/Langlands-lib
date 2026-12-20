import Langlands.LinearAlgebra.FiniteSimpleTrace
import Langlands.Endoscopy.Tempered.WeakPacket
import Langlands.Endoscopy.Packet.CoTempered
import Mathlib.RingTheory.Idempotents

/-!
# Real Levi traces: independence and the local intertwining expansion

At one real place, for modules over a test algebra cut down by an idempotent
`e` (a common finite set of `K`-types) and, in the even orthogonal case, by an
outer automorphism `θ`:

* `eq_zero_of_sum_pieceTrace`: traces on the finite pieces `e • W` of pairwise
  inequivalent simple modules are linearly independent (corner-ring argument
  and `Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero`);
* `eq_zero_of_sum_orbitTrace`: the same for outer orbits on `θ`-invariant tests;
* `RealLeviData.expansion_eq`: the trace of the normalized intertwining operator
  `R_P(w_x)` on the induced module expands as in Arthur (6.4.8);
* `RealLeviData.linearIndependent_trace`: the Levi traces are linearly
  independent on the allowed tests.

Sources: Arthur, *The Endoscopic Classification of Representations*, §6.4,
pp. 334–336; Mok, arXiv:1206.0882v5, Proposition 7.1.2 and §7.4.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace Langlands.Endoscopy.Tempered.RealLeviTraces

universe a w i s l j x r

section Corner

variable {A : Type a} [Ring A] {e : A}

theorem mem_corner (he : IsIdempotentElem e) {x : A} :
    x ∈ Subsemigroup.corner e ↔ e * x * e = x := by
  rw [Subsemigroup.mem_corner_iff he]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h, ← mul_assoc, ← mul_assoc, he.eq]
    · rw [← h, mul_assoc, he.eq]

theorem corner_eq (he : IsIdempotentElem e) (x : he.Corner) : e * x.1 * e = x.1 :=
  (mem_corner he).1 x.2

/-- The inclusion of the corner ring `e A e` into `A` as an additive map. -/
def cornerVal (he : IsIdempotentElem e) : he.Corner →+ A where
  toFun x := x.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cornerVal_injective (he : IsIdempotentElem e) :
    Function.Injective (cornerVal he) := fun _ _ h => Subtype.ext h

@[simp] theorem cornerVal_apply (he : IsIdempotentElem e) (x : he.Corner) :
    cornerVal he x = x.1 := rfl

theorem corner_one_val (he : IsIdempotentElem e) : (1 : he.Corner).1 = e := rfl

theorem corner_mul_val (he : IsIdempotentElem e) (x y : he.Corner) :
    (x * y).1 = x.1 * y.1 := rfl

theorem corner_add_val (he : IsIdempotentElem e) (x y : he.Corner) :
    (x + y).1 = x.1 + y.1 := rfl

variable [Algebra ℂ A]

/-- Complex scalars act on the corner ring `e A e`. -/
@[instance_reducible]
def cornerSMul (he : IsIdempotentElem e) : SMul ℂ he.Corner where
  smul c x := ⟨c • x.1, by
    rw [mem_corner he, mul_smul_comm, smul_mul_assoc, corner_eq he x]⟩

/-- The corner `e A e` of a complex algebra is a complex vector space. -/
@[instance_reducible]
def cornerModule (he : IsIdempotentElem e) : Module ℂ he.Corner :=
  letI := cornerSMul he
  Function.Injective.module ℂ (cornerVal he) (cornerVal_injective he) (fun _ _ => rfl)

/-- The corner `e A e` of a complex algebra is a complex algebra with unit `e`. -/
@[instance_reducible]
def cornerAlgebra (he : IsIdempotentElem e) : Algebra ℂ he.Corner :=
  letI := cornerModule he
  Algebra.ofModule
    (fun c x y => Subtype.ext (smul_mul_assoc c x.1 y.1))
    (fun c x y => Subtype.ext (mul_smul_comm c x.1 y.1))

end Corner

section Piece

variable {A : Type a} [Ring A] [Algebra ℂ A]
  (e : A) (W : Type w) [AddCommGroup W] [Module ℂ W] [Module A W] [IsScalarTower ℂ A W]

/-- The finite piece `e • W` cut out by the idempotent `e`. -/
def piece : Submodule ℂ W := LinearMap.range (DistribSMul.toLinearMap ℂ W e)

variable {e W}

theorem mem_piece (he : IsIdempotentElem e) {w : W} : w ∈ piece e W ↔ e • w = w := by
  constructor
  · rintro ⟨u, rfl⟩
    change e • e • u = e • u
    rw [← mul_smul, he.eq]
  · intro h
    exact ⟨w, h⟩

theorem smul_mem_piece (x : A) (w : W) :
    (e * x * e) • w ∈ piece e W :=
  ⟨(x * e) • w, by
    change e • (x * e) • w = (e * x * e) • w
    rw [← mul_smul, mul_assoc]⟩

/-- An element of the corner `e A e` acts on the finite piece. -/
@[instance_reducible]
def pieceSMul (he : IsIdempotentElem e) : SMul he.Corner (piece e W) where
  smul x w := ⟨x.1 • w.1, by
    rw [← corner_eq he x]
    exact smul_mem_piece x.1 w.1⟩

/-- The finite piece is a module over the corner ring. -/
@[instance_reducible]
def pieceModule (he : IsIdempotentElem e) : Module he.Corner (piece e W) :=
  letI := pieceSMul (W := W) he
  { one_smul := fun w => Subtype.ext ((mem_piece he).1 w.2)
    mul_smul := fun x y w => Subtype.ext (mul_smul x.1 y.1 w.1)
    smul_zero := fun x => Subtype.ext (smul_zero x.1)
    smul_add := fun x v w => Subtype.ext (smul_add x.1 v.1 w.1)
    add_smul := fun x y w => Subtype.ext (add_smul x.1 y.1 w.1)
    zero_smul := fun w => Subtype.ext (zero_smul A w.1) }

theorem pieceModule_smul_val (he : IsIdempotentElem e) (x : he.Corner) (w : piece e W) :
    (letI := pieceModule (W := W) he; (x • w : piece e W)).1 = x.1 • w.1 := rfl

theorem pieceModule_isScalarTower (he : IsIdempotentElem e) :
    letI := cornerModule he
    letI := pieceModule (W := W) he
    IsScalarTower ℂ he.Corner (piece e W) :=
  letI := cornerModule he
  letI := pieceModule (W := W) he
  ⟨fun c x w => Subtype.ext (smul_assoc c x.1 w.1)⟩

/-- The corner element `e x e`. -/
def cornerOf (he : IsIdempotentElem e) (x : A) : he.Corner :=
  ⟨e * x * e, (mem_corner he).2 (by rw [← mul_assoc, ← mul_assoc, he.eq, mul_assoc,
    mul_assoc, he.eq, ← mul_assoc])⟩

omit [Algebra ℂ A] in
theorem cornerOf_val (he : IsIdempotentElem e) (x : A) : (cornerOf he x).1 = e * x * e := rfl

theorem cornerOf_smul (he : IsIdempotentElem e) (x : A) (w : piece e W) :
    (cornerOf he x).1 • w.1 = e • x • w.1 := by
  rw [cornerOf_val, mul_smul, mul_smul, (mem_piece he).1 w.2]

/-- Green's corner argument, first half: the finite piece of a simple module
is a simple module over the corner ring as soon as it is nonzero. -/
theorem piece_isSimpleModule (he : IsIdempotentElem e) [IsSimpleModule A W]
    (hne : piece e W ≠ ⊥) :
    letI := pieceModule (W := W) he
    IsSimpleModule he.Corner (piece e W) := by
  let _ := pieceModule (W := W) he
  have : Nontrivial (piece e W) := Submodule.nontrivial_iff_ne_bot.mpr hne
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, fun u hu w => ?_⟩
  have hu' : u.1 ≠ 0 := fun h => hu (Subtype.ext h)
  obtain ⟨y, hy⟩ := IsSimpleModule.toSpanSingleton_surjective A hu' w.1
  refine ⟨cornerOf he y, Subtype.ext ?_⟩
  change (cornerOf he y).1 • u.1 = w.1
  rw [cornerOf_smul he y u]
  have hy' : y • u.1 = w.1 := hy
  rw [hy', (mem_piece he).1 w.2]

end Piece

section Green

variable {A : Type a} [Ring A] [Algebra ℂ A] {e : A}
  {W W' : Type w} [AddCommGroup W] [Module ℂ W] [Module A W] [IsScalarTower ℂ A W]
  [AddCommGroup W'] [Module ℂ W'] [Module A W'] [IsScalarTower ℂ A W']

/-- Green's corner argument, second half: an isomorphism of the nonzero finite
pieces over the corner ring comes from an isomorphism of the simple modules. -/
theorem nonempty_equiv_of_piece (he : IsIdempotentElem e)
    [IsSimpleModule A W] [IsSimpleModule A W']
    (hne : piece e W ≠ ⊥) (hne' : piece e W' ≠ ⊥) :
    (letI := pieceModule (W := W) he; letI := pieceModule (W := W') he;
      Nonempty (piece e W ≃ₗ[he.Corner] piece e W')) →
    Nonempty (W ≃ₗ[A] W') := by
  let _ := pieceModule (W := W) he
  let _ := pieceModule (W := W') he
  rintro ⟨φ⟩
  have : Nontrivial (piece e W) := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨u, hu⟩ := exists_ne (0 : piece e W)
  have hu1 : u.1 ≠ 0 := fun h => hu (Subtype.ext h)
  have hφu : (φ u).1 ≠ 0 := fun h =>
    hu (φ.injective (by rw [map_zero]; exact Subtype.ext h))
  -- annihilators: anything killing `u` kills `φ u`
  have hann : ∀ y : A, y • u.1 = 0 → y • (φ u).1 = 0 := by
    intro y hy
    by_contra hw
    have : Nontrivial (piece e W') := Submodule.nontrivial_iff_ne_bot.mpr hne'
    obtain ⟨p, hp⟩ := exists_ne (0 : piece e W')
    obtain ⟨z, hz⟩ := IsSimpleModule.toSpanSingleton_surjective A hw p.1
    have hz' : z • y • (φ u).1 = p.1 := hz
    have hx : cornerOf he (z * y) • u = 0 := by
      apply Subtype.ext
      change (cornerOf he (z * y)).1 • u.1 = 0
      rw [cornerOf_smul he, mul_smul, hy, smul_zero, smul_zero]
    have hx' : cornerOf he (z * y) • φ u = 0 := by
      rw [← φ.map_smul, hx, map_zero]
    apply hp
    apply Subtype.ext
    have h1 : (cornerOf he (z * y) • φ u).1 = e • (z * y) • (φ u).1 :=
      cornerOf_smul he (z * y) (φ u)
    rw [hx', mul_smul, hz', (mem_piece he).1 p.2] at h1
    exact h1.symm
  -- the factored map `W → W'`
  let f : A →ₗ[A] W := LinearMap.toSpanSingleton A W u.1
  let g : A →ₗ[A] W' := LinearMap.toSpanSingleton A W' (φ u).1
  have hf : Function.Surjective f := IsSimpleModule.toSpanSingleton_surjective A hu1
  have hker : LinearMap.ker f ≤ LinearMap.ker g := fun y hy => hann y hy
  let Ψ : W →ₗ[A] W' :=
    (LinearMap.ker f).liftQ g hker ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  have hΨ : Ψ u.1 = (φ u).1 := by
    have h1 : (f.quotKerEquivOfSurjective hf).symm u.1 = Submodule.Quotient.mk 1 := by
      rw [LinearEquiv.symm_apply_eq]
      change u.1 = (1 : A) • u.1
      rw [one_smul]
    change (LinearMap.ker f).liftQ g hker ((f.quotKerEquivOfSurjective hf).symm u.1) = _
    rw [h1, Submodule.liftQ_apply]
    change (1 : A) • (φ u).1 = _
    rw [one_smul]
  have hΨne : Ψ ≠ 0 := fun h => hφu (by rw [← hΨ, h, LinearMap.zero_apply])
  exact ⟨LinearEquiv.ofBijective Ψ (Ψ.bijective_or_eq_zero.resolve_right hΨne)⟩

end Green

section Trace

variable {A : Type a} [Ring A] [Algebra ℂ A] (e : A)
  (W : Type w) [AddCommGroup W] [Module ℂ W] [Module A W] [IsScalarTower ℂ A W]

/-- The compressed operator `w ↦ (e x e) • w` on the finite piece. -/
def pieceOp (x : A) : piece e W →ₗ[ℂ] piece e W :=
  (DistribSMul.toLinearMap ℂ W (e * x * e)).restrict fun w _ => smul_mem_piece x w

/-- The trace of `x` on the finite piece `e • W`, that is, the trace of the
finite-rank operator `(e x e) • ·` on `W`. -/
def pieceTrace (x : A) : ℂ := LinearMap.trace ℂ (piece e W) (pieceOp e W x)

variable {e W}

theorem pieceOp_apply (x : A) (w : piece e W) : (pieceOp e W x w).1 = (e * x * e) • w.1 := rfl

theorem pieceOp_add (x y : A) : pieceOp e W (x + y) = pieceOp e W x + pieceOp e W y := by
  ext w
  change (e * (x + y) * e) • w.1 = (e * x * e) • w.1 + (e * y * e) • w.1
  rw [mul_add, add_mul, add_smul]

theorem pieceTrace_add (x y : A) : pieceTrace e W (x + y) = pieceTrace e W x + pieceTrace e W y := by
  unfold pieceTrace
  rw [pieceOp_add, map_add]

theorem pieceOp_compress (he : IsIdempotentElem e) (x : A) :
    pieceOp e W (e * x * e) = pieceOp e W x := by
  ext w
  change (e * (e * x * e) * e) • w.1 = (e * x * e) • w.1
  rw [← mul_assoc, ← mul_assoc, he.eq, mul_assoc, mul_assoc, he.eq, ← mul_assoc]

theorem pieceTrace_compress (he : IsIdempotentElem e) (x : A) :
    pieceTrace e W (e * x * e) = pieceTrace e W x := by
  unfold pieceTrace
  rw [pieceOp_compress he]

/-- On the finite piece, a corner element acts by its compressed operator. -/
theorem toLinearMap_corner (he : IsIdempotentElem e) (x : he.Corner) :
    (letI := cornerModule he; letI := cornerAlgebra he; letI := pieceModule (W := W) he
      haveI := pieceModule_isScalarTower (W := W) he
      DistribSMul.toLinearMap ℂ (piece e W) x) = pieceOp e W x.1 := by
  ext w
  change x.1 • w.1 = (e * x.1 * e) • w.1
  rw [corner_eq he x]

end Trace

section Independence

variable {A : Type a} [Ring A] [Algebra ℂ A] {e : A} {ι : Type*} [Fintype ι]
  (W : ι → Type w) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, Module A (W i)]
  [∀ i, IsScalarTower ℂ A (W i)]

/-- Harish-Chandra's linear independence of characters, in its algebraic form on a
common finite piece: traces on the finite pieces `e • W i` of pairwise inequivalent
simple modules with nonzero finite-dimensional pieces satisfy no nontrivial linear
relation on the tests `x ∈ A`. -/
theorem eq_zero_of_sum_pieceTrace (he : IsIdempotentElem e)
    (simple : ∀ i, IsSimpleModule A (W i))
    (finite : ∀ i, FiniteDimensional ℂ (piece e (W i)))
    (nonzero : ∀ i, piece e (W i) ≠ ⊥)
    (inequivalent : Pairwise fun i j => ¬ Nonempty (W i ≃ₗ[A] W j))
    (c : ι → ℂ) (h : ∀ x : A, ∑ i, c i * pieceTrace e (W i) x = 0) : ∀ i, c i = 0 := by
  let _ := cornerModule he
  let _ := cornerAlgebra he
  let _ : ∀ i, Module he.Corner (piece e (W i)) := fun i => pieceModule (W := W i) he
  have : ∀ i, IsScalarTower ℂ he.Corner (piece e (W i)) := fun i =>
    pieceModule_isScalarTower (W := W i) he
  have : ∀ i, IsSimpleModule he.Corner (piece e (W i)) := fun i =>
    piece_isSimpleModule (W := W i) he (nonzero i)
  refine Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero
    (A := he.Corner) (fun i => piece e (W i)) ?_ c ?_
  · intro i j hij hequiv
    exact inequivalent hij (nonempty_equiv_of_piece he (nonzero i) (nonzero j) hequiv)
  · intro x
    have hx := h x.1
    refine Eq.trans ?_ hx
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toLinearMap_corner he x]
    rfl

end Independence

section Twist

variable {A : Type a} [Ring A] [Algebra ℂ A] {e : A}
  {W₁ W₂ : Type w} [AddCommGroup W₁] [Module ℂ W₁] [Module A W₁] [IsScalarTower ℂ A W₁]
  [AddCommGroup W₂] [Module ℂ W₂] [Module A W₂] [IsScalarTower ℂ A W₂]

/-- A `θ`-semilinear isomorphism `τ : W₁ ≃ W₂` restricts to the finite pieces
when `θ e = e`. -/
def pieceTwist (he : IsIdempotentElem e) (θ : A →ₐ[ℂ] A) (hθ : θ e = e)
    (τ : W₁ ≃ₗ[ℂ] W₂) (hτ : ∀ (x : A) (w : W₁), τ (x • w) = θ x • τ w) :
    piece e W₁ ≃ₗ[ℂ] piece e W₂ where
  toFun w := ⟨τ w.1, (mem_piece he).2 (calc
    e • τ w.1 = θ e • τ w.1 := by rw [hθ]
    _ = τ (e • w.1) := (hτ e w.1).symm
    _ = τ w.1 := by rw [(mem_piece he).1 w.2])⟩
  invFun w := ⟨τ.symm w.1, (mem_piece he).2 (by
    apply τ.injective
    rw [hτ, hθ, LinearEquiv.apply_symm_apply, (mem_piece he).1 w.2])⟩
  map_add' v w := Subtype.ext (map_add τ v.1 w.1)
  map_smul' c w := Subtype.ext (map_smul τ c w.1)
  left_inv w := Subtype.ext (τ.symm_apply_apply w.1)
  right_inv w := Subtype.ext (τ.apply_symm_apply w.1)

/-- If `W₁` is the `θ`-twist of `W₂`, the trace of `x` on `W₁` is the trace of
`θ x` on `W₂`. -/
theorem pieceTrace_twist (he : IsIdempotentElem e) (θ : A →ₐ[ℂ] A) (hθ : θ e = e)
    (τ : W₁ ≃ₗ[ℂ] W₂) (hτ : ∀ (x : A) (w : W₁), τ (x • w) = θ x • τ w) (x : A) :
    pieceTrace e W₁ x = pieceTrace e W₂ (θ x) := by
  unfold pieceTrace
  rw [← LinearMap.trace_conj' (pieceOp e W₁ x) (pieceTwist he θ hθ τ hτ)]
  congr 1
  ext w
  change τ ((e * x * e) • τ.symm w.1) = (e * θ x * e) • w.1
  rw [hτ, map_mul, map_mul, hθ, LinearEquiv.apply_symm_apply]

end Twist

section Orbits

variable {A : Type a} [Ring A] [Algebra ℂ A]

/-- The allowed tests: elements of the corner `e A e` (supported on the chosen
finite set of `K`-types) that are fixed by the outer automorphism `θ`. -/
def invariantTests (e : A) (θ : A →ₐ[ℂ] A) : Submodule ℂ A where
  carrier := {x | e * x * e = x ∧ θ x = x}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by rw [mul_add, add_mul, hx, hy], by rw [map_add, hx', hy']⟩
  zero_mem' := ⟨by rw [mul_zero, zero_mul], map_zero θ⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨by rw [mul_smul_comm, smul_mul_assoc, hx], by rw [map_smul, hx']⟩

theorem average_mem_invariantTests {e : A} (he : IsIdempotentElem e) (θ : A →ₐ[ℂ] A)
    (hθ : θ e = e) (hθθ : ∀ x, θ (θ x) = x) (x : A) :
    e * x * e + θ (e * x * e) ∈ invariantTests e θ := by
  have hc : e * (e * x * e) * e = e * x * e := by
    rw [← mul_assoc, ← mul_assoc, he.eq, mul_assoc, mul_assoc, he.eq, ← mul_assoc]
  refine ⟨?_, ?_⟩
  · have hθc : e * θ (e * x * e) * e = θ (e * (e * x * e) * e) := by
      rw [map_mul θ (e * (e * x * e)) e, map_mul θ e (e * x * e), hθ]
    rw [mul_add, add_mul, hc, hθc, hc]
  · rw [map_add, hθθ, add_comm]

variable {e : A} {R : Type*} [Fintype R] (W : R → Type w) [∀ r, AddCommGroup (W r)]
  [∀ r, Module ℂ (W r)] [∀ r, Module A (W r)] [∀ r, IsScalarTower ℂ A (W r)]
  {O : Type*} [Fintype O]

/-- Independence on `θ`-invariant tests for outer orbits. The irreducible modules
`W r` carry an involution `σ` with `W (σ r)` the `θ`-twist of `W r`, the orbits
are the classes of `orbit : R → O`, and `rep` picks a representative. Free
orbits (`σ r ≠ r`) and fixed orbits (`σ r = r`, stabilizer of order two) are both
allowed: averaging over `θ` produces the coefficient `1` or `2`. -/
theorem eq_zero_of_sum_orbitTrace (he : IsIdempotentElem e) (θ : A →ₐ[ℂ] A)
    (hθ : θ e = e) (hθθ : ∀ x, θ (θ x) = x)
    (σ : R → R) (τ : ∀ r, W (σ r) ≃ₗ[ℂ] W r)
    (hτ : ∀ r (x : A) (w : W (σ r)), τ r (x • w) = θ x • τ r w)
    (orbit : R → O) (rep : O → R) (horbit : ∀ r, orbit (σ r) = orbit r)
    (hrep : ∀ o, orbit (rep o) = o)
    (simple : ∀ r, IsSimpleModule A (W r))
    (finite : ∀ r, FiniteDimensional ℂ (piece e (W r)))
    (nonzero : ∀ r, piece e (W r) ≠ ⊥)
    (inequivalent : Pairwise fun r r' => ¬ Nonempty (W r ≃ₗ[A] W r'))
    (c : O → ℂ)
    (h : ∀ t ∈ invariantTests e θ, ∑ o, c o * pieceTrace e (W (rep o)) t = 0) :
    ∀ o, c o = 0 := by
  classical
  -- the averaged relation on all tests
  have havg : ∀ x : A, ∑ o, c o * (pieceTrace e (W (rep o)) x +
      pieceTrace e (W (σ (rep o))) x) = 0 := by
    intro x
    have hx := h _ (average_mem_invariantTests he θ hθ hθθ x)
    refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) hx
    rw [pieceTrace_add, pieceTrace_compress he,
      ← pieceTrace_twist he θ hθ (τ (rep o)) (hτ (rep o)), pieceTrace_compress he]
  let d : R → ℂ := fun r => ∑ o, c o *
    ((if rep o = r then 1 else 0) + (if σ (rep o) = r then 1 else 0))
  have hd : ∀ x : A, ∑ r, d r * pieceTrace e (W r) x = 0 := by
    intro x
    refine Eq.trans ?_ (havg x)
    simp only [d, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hd0 := eq_zero_of_sum_pieceTrace W he simple finite nonzero inequivalent d hd
  intro o
  have hdo := hd0 (rep o)
  have hsum : d (rep o) = c o *
      (1 + (if σ (rep o) = rep o then 1 else 0)) := by
    simp only [d]
    rw [Finset.sum_eq_single o]
    · simp
    · intro o' _ ho'
      have h1 : rep o' ≠ rep o := fun h => ho' (by rw [← hrep o', h, hrep])
      have h2 : σ (rep o') ≠ rep o := fun h => ho' (by
        rw [← hrep o', ← horbit, h, hrep])
      simp [h1, h2]
    · intro h
      exact absurd (Finset.mem_univ o) h
  rw [hsum] at hdo
  have hne : (1 + (if σ (rep o) = rep o then 1 else 0) : ℂ) ≠ 0 := by
    split_ifs <;> norm_num
  exact (mul_eq_zero.mp hdo).resolve_right hne

end Orbits

section Induced

/-- The trace of a block-diagonal operator on a finite product of
finite-dimensional spaces is the sum of the traces of the blocks. -/
theorem trace_pi_diag {C : Type*} [Fintype C] (U : C → Type w)
    [∀ c, AddCommGroup (U c)] [∀ c, Module ℂ (U c)] [∀ c, FiniteDimensional ℂ (U c)]
    (f : ∀ c, U c →ₗ[ℂ] U c) :
    LinearMap.trace ℂ (∀ c, U c) (LinearMap.pi fun c => f c ∘ₗ LinearMap.proj c) =
      ∑ c, LinearMap.trace ℂ (U c) (f c) := by
  classical
  have hsum : (LinearMap.pi fun c => f c ∘ₗ LinearMap.proj c) =
      ∑ c, LinearMap.single ℂ U c ∘ₗ (f c ∘ₗ LinearMap.proj c) := by
    refine LinearMap.ext fun x => funext fun d => ?_
    rw [LinearMap.sum_apply, Finset.sum_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
      LinearMap.coe_proj, Function.eval, LinearMap.pi_apply]
    simp only [Finset.sum_pi_single, Finset.mem_univ, ite_true]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
    LinearMap.comp_id]

variable {A : Type a} [Ring A] [Algebra ℂ A] (e : A)
  (I : Type w) [AddCommGroup I] [Module ℂ I] [Module A I] [IsScalarTower ℂ A I]

/-- The operator `w ↦ (e x e) • R w` on the finite piece of `I`. For an
intertwining operator `R`, this is `I(x) ∘ R = R ∘ I(x)` compressed to `e • I`. -/
def operatorOp (R : I →ₗ[A] I) (x : A) : piece e I →ₗ[ℂ] piece e I :=
  (DistribSMul.toLinearMap ℂ I (e * x * e) ∘ₗ R.restrictScalars ℂ).restrict
    fun w _ => smul_mem_piece x (R w)

/-- The trace of `R ∘ I(x)` on the finite piece `e • I`. -/
def operatorTrace (R : I →ₗ[A] I) (x : A) : ℂ :=
  LinearMap.trace ℂ (piece e I) (operatorOp e I R x)

variable {e I} {C : Type*} [Fintype C] {U : C → Type w} [∀ c, AddCommGroup (U c)]
  [∀ c, Module ℂ (U c)] [∀ c, Module A (U c)] [∀ c, IsScalarTower ℂ A (U c)]

/-- A decomposition `I ≃ ∏ U c` restricts to the finite pieces. -/
def decPiece (he : IsIdempotentElem e) (dec : I ≃ₗ[A] (∀ c, U c)) :
    piece e I ≃ₗ[ℂ] (∀ c, piece e (U c)) where
  toFun w c := ⟨dec w.1 c, (mem_piece he).2 (by
    have h : e • dec w.1 = dec w.1 := by rw [← map_smul, (mem_piece he).1 w.2]
    exact congrFun h c)⟩
  invFun F := ⟨dec.symm (fun c => (F c).1), (mem_piece he).2 (by
    rw [← map_smul]
    congr 1
    funext c
    exact (mem_piece he).1 (F c).2)⟩
  map_add' v w := funext fun c => Subtype.ext (by
    change dec (v.1 + w.1) c = dec v.1 c + dec w.1 c
    rw [map_add]
    rfl)
  map_smul' a w := funext fun c => Subtype.ext (by
    change dec (a • w.1) c = a • dec w.1 c
    rw [← algebraMap_smul A a w.1, map_smul, Pi.smul_apply, algebraMap_smul])
  left_inv w := Subtype.ext (dec.symm_apply_apply w.1)
  right_inv F := funext fun c => Subtype.ext (by
    change dec (dec.symm fun c => (F c).1) c = (F c).1
    rw [LinearEquiv.apply_symm_apply])

/-- The trace of an intertwining operator acting by scalars `κ c` on the
constituents `U c` of `I`: `tr (R ∘ I(x)) = ∑ c, κ c * tr (x | U c)`. -/
theorem operatorTrace_eq (he : IsIdempotentElem e) (dec : I ≃ₗ[A] (∀ c, U c))
    (finite : ∀ c, FiniteDimensional ℂ (piece e (U c)))
    (R : I →ₗ[A] I) (κ : C → ℂ) (hR : ∀ w c, dec (R w) c = κ c • dec w c) (x : A) :
    operatorTrace e I R x = ∑ c, κ c * pieceTrace e (U c) x := by
  unfold operatorTrace
  rw [← LinearMap.trace_conj' (operatorOp e I R x) (decPiece he dec)]
  have hconj : (decPiece he dec).conj (operatorOp e I R x) =
      LinearMap.pi fun c => (κ c • pieceOp e (U c) x) ∘ₗ LinearMap.proj c := by
    refine LinearMap.ext fun F => funext fun c => Subtype.ext ?_
    rw [LinearEquiv.conj_apply]
    change dec ((e * x * e) • R (dec.symm fun c => (F c).1)) c =
      κ c • (e * x * e) • (F c).1
    rw [map_smul, Pi.smul_apply, hR, LinearEquiv.apply_symm_apply, smul_comm]
  rw [hconj, trace_pi_diag]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

end Induced

/-- Regrouping a sum along the fibres of a map. -/
theorem sum_comp_eq_sum_card {α β : Type*} [Fintype α] [Fintype β] (k : α → β) (G : β → ℂ) :
    ∑ a, G (k a) = ∑ b, ((Finset.univ.filter fun a => k a = b).card : ℂ) * G b := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ k (fun a => G (k a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
    nsmul_eq_mul]

open WeakGlobalization

/-- The data at one real place used for the Levi traces in the weak intertwining
comparison: the archimedean test algebra with the projector `e` to a common
finite set of `K`-types and the outer automorphism `θ`, the irreducible modules
`W r` with their outer twists, the outer orbits (the packet elements `π`) with
the map `π ↦ π_M` to the Levi packet, the induced module with its constituents,
and the normalized intertwining operators with the pairings and signs. -/
structure RealLeviData {I : Type i} [Fintype I] {B : Signs I} {G : B.Presentation.{i,s}}
    (P : Signs.RealPacket.{i,s,l,j} G) (X : Type x) where
  /-- The archimedean test algebra (`K`-finite tests, unit adjoined). -/
  Alg : Type a
  [ring : Ring Alg]
  [algebra : Algebra ℂ Alg]
  /-- The projector to the chosen finite set of `K`-types. -/
  e : Alg
  /-- The outer automorphism on tests (the identity outside the even orthogonal case). -/
  θ : Alg →ₐ[ℂ] Alg
  /-- Irreducible representations occurring in the packet. -/
  Rep : Type r
  [repFintype : Fintype Rep]
  /-- Their Harish-Chandra modules. -/
  W : Rep → Type w
  [W_group : ∀ q, AddCommGroup (W q)]
  [W_complex : ∀ q, Module ℂ (W q)]
  [W_module : ∀ q, Module Alg (W q)]
  [W_tower : ∀ q, IsScalarTower ℂ Alg (W q)]
  /-- The outer twist `π ↦ π ∘ θ` on representations. -/
  σ : Rep → Rep
  /-- `W (σ q)` is the `θ`-twist of `W q`. -/
  twist : ∀ q, W (σ q) ≃ₗ[ℂ] W q
  /-- Outer orbits: the elements of the packet. -/
  Orb : Type r
  [orbFintype : Fintype Orb]
  orbit : Rep → Orb
  /-- A representative of each orbit. -/
  rep : Orb → Rep
  /-- The map `π ↦ π_M` to the Levi packet. -/
  lev : Orb → P.members
  /-- The induced module `I_P(π_M)`, summed over the Levi packet. -/
  Ind : Type w
  [Ind_group : AddCommGroup Ind]
  [Ind_complex : Module ℂ Ind]
  [Ind_module : Module Alg Ind]
  [Ind_tower : IsScalarTower ℂ Alg Ind]
  /-- Its irreducible constituents. -/
  Con : Type r
  [conFintype : Fintype Con]
  con : Con → Rep
  /-- The decomposition of the induced module into its constituents. -/
  dec : Ind ≃ₗ[Alg] (∀ c, W (con c))
  /-- The normalized intertwining operator `R_P(w_x, π̃_M, φ)` at each component `x`. -/
  op : X → (Ind →ₗ[Alg] Ind)
  /-- The pairing `⟨x, π⟩` at each component `x`. -/
  pairing : X → Orb → ℂ
  /-- The pairing `⟨x₀, π⟩` at the base point. -/
  base : Orb → ℂ
  /-- The sign `ε(π_M)`. -/
  sign : P.members → ℂ

attribute [instance] RealLeviData.ring RealLeviData.algebra RealLeviData.repFintype
  RealLeviData.W_group RealLeviData.W_complex RealLeviData.W_module RealLeviData.W_tower
  RealLeviData.orbFintype RealLeviData.Ind_group RealLeviData.Ind_complex
  RealLeviData.Ind_module RealLeviData.Ind_tower RealLeviData.conFintype

namespace RealLeviData

variable {I : Type i} [Fintype I] {B : Signs I} {G : B.Presentation.{i,s}}
  {P : Signs.RealPacket.{i,s,l,j} G} {X : Type x}
  (D : RealLeviData P X)

/-- The hypotheses at a real place. -/
structure Hypotheses (emb : X → G.S) : Prop where
  /-- `e` is an idempotent (a finite sum of `K`-type projectors). -/
  idempotent : IsIdempotentElem D.e
  /-- `θ` preserves the chosen `K`-types. -/
  θ_e : D.θ D.e = D.e
  /-- `θ` is an involution. -/
  θ_invol : ∀ t, D.θ (D.θ t) = t
  /-- `twist q` intertwines `W (σ q)` with the `θ`-twist of `W q`. -/
  twist_smul : ∀ q (t : D.Alg) (w : D.W (D.σ q)), D.twist q (t • w) = D.θ t • D.twist q w
  /-- Twisting stays in the orbit. -/
  orbit_σ : ∀ q, D.orbit (D.σ q) = D.orbit q
  /-- `rep o` lies in the orbit `o`. -/
  orbit_rep : ∀ o, D.orbit (D.rep o) = o
  /-- An orbit consists of its representative and the twist of it. -/
  fibre : ∀ q, D.rep (D.orbit q) = q ∨ D.σ (D.rep (D.orbit q)) = q
  /-- Irreducibility. -/
  simple : ∀ q, IsSimpleModule D.Alg (D.W q)
  /-- Admissibility: the finite pieces are finite dimensional. -/
  finite : ∀ q, FiniteDimensional ℂ (piece D.e (D.W q))
  /-- The chosen `K`-types occur in every representation. -/
  nonzero : ∀ q, piece D.e (D.W q) ≠ ⊥
  /-- Distinct representations are inequivalent. -/
  inequivalent : Pairwise fun q q' => ¬ Nonempty (D.W q ≃ₗ[D.Alg] D.W q')
  /-- Every Levi member has a constituent above it. -/
  occurs : ∀ m, ∃ c, D.lev (D.orbit (D.con c)) = m
  /-- The base-point pairing takes values `± 1`. -/
  base_sign : ∀ o, D.base o = 1 ∨ D.base o = -1
  /-- The signs `ε(π_M)` are `± 1`. -/
  sign_sign : ∀ m, D.sign m = 1 ∨ D.sign m = -1
  /-- The real local relation: `R_P(w_x)` acts on the constituent `π` by
  `ε(π_M) ⟨x, π⟩`. -/
  local_relation : ∀ b w c, D.dec (D.op b w) c =
    (D.sign (D.lev (D.orbit (D.con c))) * D.pairing b (D.orbit (D.con c))) • D.dec w c
  /-- Compatibility of the pairing with the Levi labels at the base point:
  `⟨x₀ x_M, π⟩ = ⟨x₀, π⟩ ⟨x_M, π_M⟩`. -/
  torsor : ∀ b o, D.pairing b o =
    D.base o * Packet.parityCharacter (P.label (D.lev o) (P.restrict (emb b)))

/-- The allowed tests: `θ`-invariant tests with `K`-types in the chosen set. -/
abbrev Tests : Submodule ℂ D.Alg := invariantTests D.e D.θ

/-- The character `f ↦ tr π(f)` of an outer orbit, on its representative. -/
def orbitTrace (o : D.Orb) (t : D.Alg) : ℂ := pieceTrace D.e (D.W (D.rep o)) t

/-- The trace of `R_P(w_{x₀}) ∘ I_P(π_M, f)` with the sign `ε(π_M)` removed:
the sum of `⟨x₀, π⟩ tr π(f)` over the constituents `π` above `π_M`. -/
def trace (m : P.members) (t : D.Alg) : ℂ :=
  ∑ c ∈ Finset.univ.filter (fun c => D.lev (D.orbit (D.con c)) = m),
    D.base (D.orbit (D.con c)) * pieceTrace D.e (D.W (D.con c)) t

/-- The local factor `tr (R_P(w_x) ∘ I_P(f))` at the component `x`. -/
def expansion (b : X) (t : D.Alg) : ℂ := operatorTrace D.e D.Ind (D.op b) t

/-- The coefficient `ε(π_M)`. -/
def scalar (m : P.members) : ℂ := D.sign m

variable {D}

theorem scalar_ne_zero {emb : X → G.S} (H : D.Hypotheses emb) (m : P.members) :
    D.scalar m ≠ 0 := by
  unfold scalar
  rcases H.sign_sign m with h | h <;> rw [h] <;> norm_num

/-- The local expansion of the normalized intertwining trace. -/
theorem expansion_eq {emb : X → G.S} (H : D.Hypotheses emb) (b : X) (t : D.Alg) :
    D.expansion b t = ∑ m, D.scalar m *
      Packet.parityCharacter (P.label m (P.restrict (emb b))) * D.trace m t := by
  classical
  unfold expansion
  rw [operatorTrace_eq H.idempotent D.dec (fun c => H.finite (D.con c)) (D.op b) _
    (H.local_relation b) t]
  simp only [trace, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun c => D.lev (D.orbit (D.con c)))]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c hc => ?_
  have hm : D.lev (D.orbit (D.con c)) = m := (Finset.mem_filter.1 hc).2
  rw [H.torsor, hm, scalar]
  ring

/-- On allowed tests, a constituent contributes the character of its orbit. -/
theorem pieceTrace_eq_orbitTrace {emb : X → G.S} (H : D.Hypotheses emb) (q : D.Rep)
    (t : D.Alg) (ht : t ∈ D.Tests) :
    pieceTrace D.e (D.W q) t = D.orbitTrace (D.orbit q) t := by
  unfold orbitTrace
  rcases H.fibre q with h | h
  · exact congrArg (fun q' => pieceTrace D.e (D.W q') t) h.symm
  · have h1 : pieceTrace D.e (D.W (D.σ (D.rep (D.orbit q)))) t =
        pieceTrace D.e (D.W (D.rep (D.orbit q))) t := by
      rw [pieceTrace_twist H.idempotent D.θ H.θ_e (D.twist _) (H.twist_smul _) t, ht.2]
    rw [← h1]
    exact congrArg (fun q' => pieceTrace D.e (D.W q') t) h.symm

/-- Linear independence of the Levi traces on the allowed tests. -/
theorem linearIndependent_trace {emb : X → G.S} (H : D.Hypotheses emb) :
    LinearIndependent ℂ (fun m (t : D.Tests) => D.trace m t) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg m
  -- the relation, regrouped over the outer orbits
  let n : D.Orb → ℂ := fun o =>
    ((Finset.univ.filter fun c => D.orbit (D.con c) = o).card : ℂ)
  have hrel : ∀ t ∈ D.Tests,
      ∑ o, (n o * (g (D.lev o) * D.base o)) * D.orbitTrace o t = 0 := by
    intro t ht
    have h1 := congrFun hg ⟨t, ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    refine Eq.trans ?_ h1
    have h2 : ∀ m', g m' * D.trace m' t = ∑ c ∈ Finset.univ.filter
        (fun c => D.lev (D.orbit (D.con c)) = m'),
        g (D.lev (D.orbit (D.con c))) * D.base (D.orbit (D.con c)) *
          D.orbitTrace (D.orbit (D.con c)) t := by
      intro m'
      simp only [trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [(Finset.mem_filter.1 hc).2, pieceTrace_eq_orbitTrace H (D.con c) t ht]
      ring
    simp only [h2]
    rw [Finset.sum_fiberwise Finset.univ (fun c => D.lev (D.orbit (D.con c)))
      (fun c => g (D.lev (D.orbit (D.con c))) * D.base (D.orbit (D.con c)) *
        D.orbitTrace (D.orbit (D.con c)) t)]
    rw [sum_comp_eq_sum_card (fun c => D.orbit (D.con c))
      (fun o => g (D.lev o) * D.base o * D.orbitTrace o t)]
    refine Finset.sum_congr rfl fun o _ => ?_
    ring
  have hzero := eq_zero_of_sum_orbitTrace D.W H.idempotent D.θ H.θ_e H.θ_invol D.σ D.twist
    H.twist_smul D.orbit D.rep H.orbit_σ H.orbit_rep H.simple H.finite H.nonzero
    H.inequivalent _ hrel
  obtain ⟨c, hc⟩ := H.occurs m
  have h := hzero (D.orbit (D.con c))
  rw [hc] at h
  have hn : n (D.orbit (D.con c)) ≠ 0 := by
    have : 0 < (Finset.univ.filter fun c' => D.orbit (D.con c') = D.orbit (D.con c)).card :=
      Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, rfl⟩⟩
    exact Nat.cast_ne_zero.2 this.ne'
  have hb : D.base (D.orbit (D.con c)) ≠ 0 := by
    rcases H.base_sign (D.orbit (D.con c)) with h' | h' <;> rw [h'] <;> norm_num
  have := (mul_eq_zero.1 h).resolve_left hn
  exact (mul_eq_zero.1 this).resolve_right hb

end RealLeviData

end Langlands.Endoscopy.Tempered.RealLeviTraces
