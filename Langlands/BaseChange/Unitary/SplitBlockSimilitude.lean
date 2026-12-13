import Langlands.BaseChange.Unitary.PartnerProjectionBaseChange
import Langlands.GroupScheme.RelativeLevi.BlockPointModel

/-! # The general linear presentation of split block similitudes -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

open GroupScheme Langlands.GeneralLinear MatrixPattern AdjointPattern

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w} (P : PartnerProjection c)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))
  (B : W → BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)


set_option maxHeartbeats 800000 in
theorem AdjointPattern.inclusion_comp {p q r : AdjointPattern bar n} (hp : p ≤ q) (hq : q ≤ r)
    (hr : p ≤ r) :
    inclusionHom c hc b hp ≫ inclusionHom c hc b hq = inclusionHom c hc b hr := by
  apply hom_ext_points
  intro T x
  apply (r.matrixPoints c hc b T).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, matrixPoints_inclusion, matrixPoints_inclusion,
    matrixPoints_inclusion]
  rfl

namespace PartnerProjection

private abbrev supported (D : BlockShape n) (A : Type u) [CommRing A] :=
  subalgebra A A D.sameBlock D.sameBlock_refl D.sameBlock_trans

private def singletonCoordinates {D : BlockShape n} {A : Type u} [CommRing A] :
    (supported D A)ˣ × Aˣ →* BlockCoordinates.Data Unit n A where
  toFun x := (fun _ => x.1.val.val, fun _ => x.2.val)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem singleton_injective (D : BlockShape n) (A : Type u) [CommRing A] :
    Function.Injective (singletonCoordinates (D := D) (A := A)) := by
  intro x y h
  exact Prod.ext (Units.ext (Subtype.ext (congrArg (fun z => z.1 ()) h)))
    (Units.ext (congrArg (fun z => z.2 ()) h))

private theorem singleton_surjective (D : BlockShape n) {A : Type u} [CommRing A]
    (x : (BlockCoordinates.Data Unit n A)ˣ)
    (hx : BlockCoordinates.Supported (fun _ i => (D.coordinateBlock i).val) x.val)
    (hy : BlockCoordinates.Supported (fun _ i => (D.coordinateBlock i).val) x.inv) :
    ∃ y : (supported D A)ˣ × Aˣ, singletonCoordinates y = x.val := by
  let a : supported D A := ⟨x.val.1 (), fun i j h => hx () i j (fun e => h (Fin.ext e))⟩
  let b : supported D A := ⟨x.inv.1 (), fun i j h => hy () i j (fun e => h (Fin.ext e))⟩
  let g : (supported D A)ˣ := ⟨a,b, Subtype.ext (congrArg (fun z => z.1 ()) x.val_inv),
    Subtype.ext (congrArg (fun z => z.1 ()) x.inv_val)⟩
  let m : Aˣ := ⟨x.val.2 (), x.inv.2 (), congrArg (fun z => z.2 ()) x.val_inv,
    congrArg (fun z => z.2 ()) x.inv_val⟩
  exact ⟨(g,m), Prod.ext (funext fun ⟨⟩ => rfl) (funext fun ⟨⟩ => rfl)⟩

local notation "π₀" => inclusionHom c hc b (upper_le_blocks B hB)
local notation "t₀" => inclusionHom c hc b (diagonal_le (upper B hB))

set_option maxHeartbeats 1000000 in
/-- The selected matrix block and its multiplier form a block point model. -/
def pointModel : BlockPointModel (fun (_ : Unit) i => ((B P.index).coordinateBlock i).val) ((blocks B hB).group c hc b) where
  coord T := (singletonCoordinates (D := B P.index) (A := Γ(T.left, ⊤))).comp
    (P.splitPoints hc (blocks B hB) b T).toMonoidHom
  restrict a x := by
    apply Prod.ext
    · funext _
      exact Matrix.ext (P.splitPoints_entry hc (blocks B hB) b a x)
    · exact funext fun _ => P.splitPoints_scalar hc (blocks B hB) b a x
  faithful T := (singleton_injective (B P.index) Γ(T.left, ⊤)).comp
    (P.splitPoints hc (blocks B hB) b T).injective
  supported T x _ i j h := (P.splitPoints hc (blocks B hB) b T x).1.val.property i j
    (fun e => h (congrArg Fin.val e))
  lift T x hx hy := by
    obtain ⟨y,hy⟩ := singleton_surjective (B P.index) x hx hy
    let e := P.splitPoints hc (blocks B hB) b T
    obtain ⟨z,rfl⟩ := e.surjective y
    exact ⟨z,hy⟩

set_option maxHeartbeats 800000 in
theorem diagonal_test : (P.pointModel hc b B hB).Diagonal
    (T := diagonalGroup c hc b n) (t₀ ≫ π₀) := by
  intro T x
  erw [inclusion_comp hc b (diagonal_le (upper B hB)) (upper_le_blocks B hB)
    (diagonal_le (blocks B hB)), P.mem_diagonal hc (blocks B hB) b]
  exact ⟨fun h _ => h, fun h => h ()⟩

set_option maxHeartbeats 800000 in
theorem triangular_test : (P.pointModel hc b B hB).Triangular π₀ := by
  intro T x
  rw [P.mem_upper hc b B hB]
  exact ⟨fun h _ => h, fun h => h ()⟩

set_option maxHeartbeats 1000000 in
theorem unitriangular_test : (P.pointModel hc b B hB).Unitriangular π₀
    (unitriangularHom B hB c hc b) := by
  intro T x
  rw [P.mem_unitriangular hc b B hB]
  have he := P.splitPoints_inclusion hc b (upper_le_blocks B hB) x
  change _ ↔ (fun _ : Unit => (P.splitPoints hc (blocks B hB) b T (x ≫ (π₀).hom.hom)).2.val) = 1 ∧
    ∀ (_ : Unit) i, (P.splitPoints hc (blocks B hB) b T (x ≫ (π₀).hom.hom)).1.val.val i i = 1
  rw [he.1, he.2]
  exact ⟨fun ⟨h,h'⟩ => ⟨funext fun _ => congrArg Units.val h, fun _ => h'⟩,
    fun ⟨h,h'⟩ => ⟨Units.ext (congrFun h ()), h' ()⟩⟩

/-- A split presentation for the full block group, diagonal torus and upper subgroup. -/
def presentation : BlockPresentation (T := diagonalGroup c hc b n) (t₀ ≫ π₀) π₀ :=
  (P.pointModel hc b B hB).presentation (diagonal_composite_closed B hB c hc b)
    (inclusion_closed c hc b _) (P.diagonal_test hc b B hB) (P.triangular_test hc b B hB)

end PartnerProjection
end Langlands.BaseChange.Unitary
