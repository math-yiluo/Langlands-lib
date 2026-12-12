import Langlands.BaseChange.Unitary.AntidiagonalProductAdjoint
import Langlands.Group.GL.BlockPatternAlgebra
import Langlands.Shimura.Unitary.SimilitudeSchemeAlgebraEmbedding
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Closed inclusions of block similitude group schemes -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open GeneralLinear Shimura MatrixPattern GroupScheme Shimura.AlgebraInvolution.SchemeModel

universe u

/-- A family of matrix supports preserved by conjugate antidiagonal transpose. -/
structure AdjointPattern {W : Type u} (bar : W → W) (n : ℕ) where
  rel : W → Fin n → Fin n → Prop
  [dec : ∀ w, DecidableRel (rel w)]
  refl : ∀ w i, rel w i i
  trans : ∀ w ⦃i j k⦄, rel w i j → rel w j k → rel w i k
  stable : ∀ w i j, rel (bar w) j.rev i.rev → rel w i j

attribute [instance] AdjointPattern.dec

namespace AdjointPattern

variable {W : Type u} {bar : W → W} {n : ℕ}

/-- The diagonal support. -/
def diagonal (bar : W → W) (n : ℕ) : AdjointPattern bar n where
  rel _ i j := i = j
  refl _ _ := rfl
  trans _ _ _ _ h k := h.trans k
  stable _ _ _ h := (Fin.rev_inj.mp h).symm

variable (B : W → BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)

/-- The block diagonal support. -/
def blocks (hB : ∀ w, B (bar w) = (B w).reverse) : AdjointPattern bar n where
  rel w := (B w).sameBlock
  refl w := (B w).sameBlock_refl
  trans w := (B w).sameBlock_trans
  stable w i j := by rw [hB]; exact ((B w).sameBlock_reverse_rev i j).mp

/-- The upper triangular support in the block diagonal algebra. -/
def upper (hB : ∀ w, B (bar w) = (B w).reverse) : AdjointPattern bar n where
  rel w := (B w).upperBlock
  refl w := (B w).upperBlock_refl
  trans w := (B w).upperBlock_trans
  stable w i j := by rw [hB]; exact ((B w).upperBlock_reverse_rev i j).mp

instance : LE (AdjointPattern bar n) := ⟨fun p q => ∀ w i j, p.rel w i j → q.rel w i j⟩

theorem diagonal_le (p : AdjointPattern bar n) : diagonal bar n ≤ p := by
  intro w i j h
  change i = j at h
  subst j
  exact p.refl w i

theorem upper_le_blocks : upper B hB ≤ blocks B hB := fun _ _ _ h => h.1

theorem upper_antisymm : ∀ w ⦃i j⦄, (upper B hB).rel w i j → (upper B hB).rel w j i → i = j :=
  fun _ _ _ h k => le_antisymm h.2 k.2

variable {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)]
  [∀ w, Algebra R (E w)] (p q : AdjointPattern bar n)

/-- The support subalgebra. -/
abbrev algebra (R : Type u) [CommRing R] (E : W → Type u) [∀ w, CommRing (E w)]
    [∀ w, Algebra R (E w)] := piSubalgebra R E p.rel p.refl p.trans

variable (c : ∀ w, E (bar w) →ₐ[R] E w)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)

/-- The involution on the support subalgebra. -/
abbrev adjoint : AlgebraInvolution R (p.algebra R E) :=
  antidiagonalPatternAdjoint bar c hc p.rel p.refl p.trans p.stable

variable [Fintype W] {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))

/-- The basis of allowed entries with coefficient bases in each component. -/
abbrev entryBasis := piBasis R E p.rel p.refl p.trans b

/-- The affine group scheme of similitudes with the prescribed matrix support. -/
abbrev group : GroupScheme (Spec (CommRingCat.of R)) :=
  groupScheme (p.entryBasis b) (p.adjoint c hc)

variable {p q}

/-- Extension by the same matrix entries to a larger support. -/
def inclusion (h : p ≤ q) : p.algebra R E →ₐ[R] q.algebra R E :=
  Subalgebra.inclusion (by
    intro x hx
    rw [algebra, mem_piSubalgebra] at hx ⊢
    exact fun w i j hij => hx w i j (mt (h w i j) hij))

/-- The closed inclusion of similitude schemes arising from nested supports. -/
def inclusionHom (h : p ≤ q) : p.group c hc b ⟶ q.group c hc b :=
  mapHom (p.adjoint c hc) (q.adjoint c hc) (p.entryBasis b) (q.entryBasis b)
    (inclusion h) (fun _ => rfl)

theorem inclusion_closed (h : p ≤ q) : IsClosedSubgroup (inclusionHom c hc b h) :=
  isClosedSubgroup_mapHom (p.adjoint c hc) (q.adjoint c hc) (p.entryBasis b) (q.entryBasis b)
    (inclusion h) (fun _ => rfl)
    ((piEntryProjection R E p.rel p.refl p.trans).comp (q.algebra R E).val.toLinearMap)
    (fun x => piEntryProjection_val R E p.rel p.refl p.trans x)

/-- Taking the diagonal of an upper triangular similitude retains its multiplier. -/
def diagonalHom : (upper B hB).group c hc b ⟶ (diagonal bar n).group c hc b :=
  mapHom ((upper B hB).adjoint c hc) ((diagonal bar n).adjoint c hc)
    ((upper B hB).entryBasis b) ((diagonal bar n).entryBasis b)
    (piDiagonalProjection (upper_antisymm B hB))
    (piDiagonalProjection_equivariant (antidiagonalProductAdjoint bar c hc) bar Fin.rev
      Fin.rev_injective (fun w => (c w).toRingHom) (antidiagonalProductAdjoint_apply bar c hc)
      (upper B hB).stable (upper_antisymm B hB))

/-- The kernel inclusion imposes diagonal entries one and multiplier one. -/
abbrev unitriangularHom := kernelι (diagonalHom B hB c hc b)

/-- The diagonal algebra is a product of the coefficient rings. -/
def diagonalEquiv (bar : W → W) (n : ℕ) (R : Type u) [CommRing R]
    (E : W → Type u) [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)] :
    (∀ w, Fin n → E w) ≃ₐ[R] (diagonal bar n).algebra R E where
  toFun x := ⟨fun w => Matrix.diagonal (x w), fun w _ i j h => Matrix.diagonal_apply_ne _ h⟩
  invFun x w i := x.val w i i
  left_inv x := funext fun w => funext fun i => Matrix.diagonal_apply_eq _ _
  right_inv x := by
    apply Subtype.ext
    funext w
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      exact Matrix.diagonal_apply_eq _ _
    · exact (Matrix.diagonal_apply_ne _ h).trans (x.property w (Set.mem_univ w) i j h).symm
  map_mul' x y := Subtype.ext (funext fun w => map_mul (Matrix.diagonalAlgHom R) (x w) (y w))
  map_add' x y := Subtype.ext (funext fun w => map_add (Matrix.diagonalAlgHom R) (x w) (y w))
  commutes' r := Subtype.ext (funext fun w =>
    (Matrix.diagonalAlgHom (n := Fin n) (α := E w) R).commutes r)

omit [Fintype W] in
private theorem diagonal_tensor_comm (S : Type u) [CommRing S] [Algebra R S]
    (x y : S ⊗[R] (diagonal bar n).algebra R E) : x * y = y * x := by
  let e := (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) (diagonalEquiv bar n R E)).symm
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

/-- Diagonal similitudes form a commutative group scheme. -/
def diagonalGroup (n : ℕ) : CommGroupScheme (Spec (CommRingCat.of R)) where
  toGrp := (diagonal bar n).group c hc b
  comm := by
    apply (isCommMonObj_iff_isMulCommutative _).mpr
    intro T
    refine ⟨⟨fun x y => ?_⟩⟩
    let e := pointsEquiv ((diagonal bar n).entryBasis b) ((diagonal bar n).adjoint c hc) T
    apply e.injective
    rw [map_mul, map_mul]
    apply Subtype.ext
    apply Prod.ext
    · exact Units.ext (diagonal_tensor_comm _ (e x).val.1.val (e y).val.1.val)
    · exact mul_comm (e x).val.2 (e y).val.2

theorem diagonal_composite_closed : IsClosedSubgroup
    (inclusionHom c hc b (diagonal_le (upper B hB)) ≫
      inclusionHom c hc b (upper_le_blocks B hB)) := by
  have : IsClosedImmersion (inclusionHom c hc b (diagonal_le (upper B hB))).hom.hom.left :=
    inclusion_closed c hc b _
  have : IsClosedImmersion (inclusionHom c hc b (upper_le_blocks B hB)).hom.hom.left :=
    inclusion_closed c hc b _
  change IsClosedImmersion ((inclusionHom c hc b (diagonal_le (upper B hB))).hom.hom.left ≫
    (inclusionHom c hc b (upper_le_blocks B hB)).hom.hom.left)
  infer_instance

end AdjointPattern

end Langlands.BaseChange.Unitary
