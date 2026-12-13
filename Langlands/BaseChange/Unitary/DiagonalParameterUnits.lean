import Langlands.BaseChange.Unitary.DiagonalParameter
import Langlands.BaseChange.Unitary.PartnerScalarNorm
import Langlands.BaseChange.Unitary.BlockSimilitudePoints

/-! # Independent unit entries of diagonal similitudes -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.BaseChange.Unitary.DiagonalParameter

open AdjointPattern PartnerProjection

variable {W : Type u} {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w}
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)

/-- Read the diagonal with the matrix index first. -/
def entries (bar : W → W) (n : ℕ) (R : Type u) [CommRing R] (E : W → Type u)
    [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)] :
    (diagonal bar n).algebra R E ≃ₐ[R] (Fin n → ∀ w, E w) :=
  (diagonalEquiv bar n R E).symm.trans
    { toFun := fun x i w => x w i
      invFun := fun x w i => x i w
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

/-- All diagonal entries and the multiplier before imposing the similitude equation. -/
def tuples (bar : W → W) (n : ℕ) (R : Type u) [CommRing R] (E : W → Type u)
    [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)] :
    ((diagonal bar n).algebra R E)ˣ × Rˣ ≃* (Fin n → (∀ w, E w)ˣ) × Rˣ :=
  MulEquiv.prodCongr ((Units.mapEquiv (entries bar n R E).toMulEquiv).trans MulEquiv.piUnits)
    (MulEquiv.refl _)

local notation "p₀" => diagonal bar n

theorem relation_iff (x : ((p₀).algebra R E)ˣ × Rˣ) :
    x ∈ ((p₀).adjoint c hc).similitudes ↔ Relation (Units.map (conjugate c).toMonoidHom)
      (Units.map (algebraMap R (∀ w, E w)).toMonoidHom) (tuples bar n R E x) := by
  rw [((p₀).adjoint c hc).mem_similitudes_iff]
  change x.1.val * (p₀).adjoint c hc x.1.val = algebraMap R _ x.2.val ↔ _
  rw [← (entries bar n R E).injective.eq_iff, map_mul, AlgEquiv.commutes]
  constructor
  · intro h i
    exact Units.ext (congrFun h i)
  · intro h
    exact funext fun i => congrArg Units.val (h i)

/-- Retained diagonal unit entries and free multipliers. -/
def independent (n : ℕ) : ((diagonal bar n).adjoint c hc).similitudes →*
    (First n → (∀ w, E w)ˣ) × (Extra n → Rˣ) :=
  project.comp ((tuples bar n R E).toMonoidHom.comp ((diagonal bar n).adjoint c hc).similitudes.subtype)

variable (hi : Function.Injective (algebraMap R (∀ w, E w))) (hn : ScalarNorm c)

include hi hn in
theorem independent_bijective (n : ℕ) : Function.Bijective (independent hc n) := by
  let d := Units.map (conjugate c).toMonoidHom
  let s := Units.map (algebraMap R (∀ w, E w)).toMonoidHom
  have hσ : Function.Involutive d := fun x => Units.ext (funext (hc x.val))
  have hs : Function.Injective s := fun x y h => Units.ext (hi (congrArg Units.val h))
  have hsc : ∀ a : Rˣ, d (s a) = s a := fun a => Units.ext ((conjugate c).commutes a.val)
  constructor
  · intro x y he
    exact Subtype.ext ((tuples bar n R E).injective (injective d s hs
      ((relation_iff hc x.val).mp x.property) ((relation_iff hc y.val).mp y.property) he))
  · intro p
    obtain ⟨x,hx,hp⟩ := lift d s hσ hsc (hn.units hi) p
    obtain ⟨y,rfl⟩ := (tuples bar n R E).surjective x
    exact ⟨⟨y,(relation_iff hc y).mpr hx⟩,hp⟩

/-- Parametrize diagonal similitudes by independent coefficient and scalar units. -/
def unitsEquiv (n : ℕ) : ((diagonal bar n).adjoint c hc).similitudes ≃*
    (First n → (∀ w, E w)ˣ) × (Extra n → Rˣ) :=
  MulEquiv.ofBijective (independent hc n) (independent_bijective hc hi hn n)

open Shimura MatrixPattern Shimura.AlgebraInvolution.SchemeModel

variable [Fintype W] [DecidableEq W] {κ : W → Type u} [∀ w, Fintype (κ w)]
  (b : ∀ w, Module.Basis (κ w) R (E w))
  (ht : ScalarTrace c) (i : W) [Nontrivial (E i)]

local notation "R₀" => CommRingCat.of R
local notation "𝒜" T => (Opposite.unop (Functor.obj (algΓ R₀) T) : CommAlgCat R₀)

/-- Independent entries of a diagonal similitude over any test scheme. -/
def testEquiv (n : ℕ) (T : Over (Spec R₀)) :
    (T ⟶ ((diagonal bar n).group c hc b).X) ≃*
    (First n → (∀ w, (𝒜 T) ⊗[R] E w)ˣ) × (Extra n → (𝒜 T)ˣ) := by
  letI : Module.Free R (E i) := Module.Free.of_basis (b i)
  exact ((diagonal bar n).matrixPoints c hc b T).trans
    (unitsEquiv (E := fun w => (𝒜 T) ⊗[R] E w) (baseChangePartnerConj_involutive bar c hc (𝒜 T))
      (scalar_injective (E := E) (𝒜 T) i) (hn.baseChange hc (𝒜 T) ht) n)

private theorem entry_map (p : AdjointPattern bar n) {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : A ⊗[R] p.algebra R E) (w : W) (j k : Fin n) :
    (piBaseChangeEquiv R E p.rel p.refl p.trans B
      (AlgebraInvolution.changeCoefficients f.hom x)).val w j k =
    AlgebraInvolution.changeCoefficients f.hom
      ((piBaseChangeEquiv R E p.rel p.refl p.trans A x).val w j k) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change (piBaseChangeEquiv R E p.rel p.refl p.trans B
      (f a ⊗ₜ[R] x)).val w j k = _
    rw [piBaseChangeEquiv_tmul_apply, piBaseChangeEquiv_tmul_apply]
    rfl
  | add x y hx hy =>
    simp only [map_add, Subalgebra.coe_add, Pi.add_apply, Matrix.add_apply, hx, hy]

set_option maxHeartbeats 600000 in
theorem testEquiv_entry {T T' : Over (Spec R₀)} (a : T' ⟶ T) (x : T ⟶ ((p₀).group c hc b).X)
    (j : First n) (w : W) :
    ((testEquiv hc hn b ht i n T' (a ≫ x)).1 j).val w =
    AlgebraInvolution.changeCoefficients ((algΓ R₀).map a).unop.hom
      (((testEquiv hc hn b ht i n T x).1 j).val w) := by
  change (piBaseChangeEquiv R E (p₀).rel (p₀).refl (p₀).trans (𝒜 T')
    (pointsEquiv ((p₀).entryBasis b) ((p₀).adjoint c hc) T' (a ≫ x)).val.1.val).val w j.val j.val = _
  rw [pointsEquiv_naturality ((p₀).entryBasis b) ((p₀).adjoint c hc) a x]
  exact entry_map (p₀) ((algΓ R₀).map a).unop
    (pointsEquiv ((p₀).entryBasis b) ((p₀).adjoint c hc) T x).val.1.val w j.val j.val

theorem testEquiv_scalar {T T' : Over (Spec R₀)} (a : T' ⟶ T) (x : T ⟶ ((p₀).group c hc b).X)
    (j : Extra n) :
    ((testEquiv hc hn b ht i n T' (a ≫ x)).2 j).val =
      a.left.appTop ((testEquiv hc hn b ht i n T x).2 j).val := by
  change (pointsEquiv ((p₀).entryBasis b) ((p₀).adjoint c hc) T' (a ≫ x)).val.2.val = _
  rw [pointsEquiv_naturality ((p₀).entryBasis b) ((p₀).adjoint c hc) a x]
  rfl

end Langlands.BaseChange.Unitary.DiagonalParameter
