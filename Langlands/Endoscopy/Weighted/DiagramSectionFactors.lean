import Langlands.Endoscopy.Weighted.SignedSectionRanks
import Langlands.Endoscopy.Weighted.DiagramSectionChamber

/-! # Matrix factors in a chamber of the absolute word -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.AbsoluteWord.Projected
open Nonstandard DiagramRootSymmetry
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {J M : Type*} [Group J] [MulDistribMulAction Λ J] [CommGroup M]
  {I : Type} [Fintype I] {n : Λ → J} {j : M →* J} {u : AbsoluteWord I n}
  {y : a.Pos → M} (d : u.Projected a j y) {h : Λ} {i : a.Pos} (w : a.AdjacentChamber h i)

def element : u.L := (d.lift w).l * u.pull h * (d.lift w).l⁻¹

def value : J := d.restriction.inChamber (d.lift w).l h

/-- Carry a simple representative back from the positive system of the
absolute section, then change the embedding by `g`. -/
def carry (g : J) : u.G →* J :=
  (MulAut.conj g).toMonoidHom.comp (u.m.comp
    (((MulDistribMulAction.toMulAut u.L u.G) (d.lift w).l⁻¹).toMonoidHom.comp
      (MulAut.conj (u.word (d.lift w).l)⁻¹).toMonoidHom))

/-- The words are normalized on the based subgroup, and the reflection
in the new chamber fixes the lift used to change chambers. -/
structure Normalized (d : u.Projected a j y) (w : a.AdjacentChamber h i) : Prop where
  based : ∀ b, (∀ k, u.o.signs.neg b k = false) → u.word b = 1
  fixed : d.element w • u.word (d.lift w).l = u.word (d.lift w).l

theorem flips (k : u.o.pos) : u.o.signs.neg (d.element w) k = true ↔
    d.p.positiveIndex (u.o.signs.back (d.lift w).l k) = i := by
  have he := d.inversions w (u.o.signs.back (d.lift w).l k)
  change u.o.signs.neg (d.element w) (u.o.signs.perm (d.lift w).l
    ((u.o.signs.perm (d.lift w).l).symm k)) = true ↔ _ at he
  rwa [Equiv.apply_symm_apply] at he

variable {d w} (R : d.Normalized w) {g : J} (hg : h • g = g)

include R hg in
theorem Normalized.value_eq : g * d.value w * (h • g)⁻¹ = d.carry w g (u.word (d.element w)) := by
  let l := (d.lift w).l
  change g * u.m (l⁻¹ • ((u.word l)⁻¹ * (u.word (d.element w) * d.element w • u.word l))) *
    (h • g)⁻¹ = g * u.m (l⁻¹ • ((u.word l)⁻¹ * u.word (d.element w) * (u.word l)⁻¹⁻¹)) * g⁻¹
  rw [hg,inv_inv,R.fixed,mul_assoc (u.word l)⁻¹]

variable {O S : Type*} [Fintype O] [Group S] (φ : O → S →* J)
  (comm : Pairwise fun k l => ∀ x y, Commute (φ k x) (φ l y))

namespace Normalized
include R hg

theorem simple (b : O → u.L) (x : O → u.o.pos) (v : O → S)
    (hs : ∀ k, u.o.signs.SimpleLift u.G (b k) (x k)) (hx : Function.Injective x)
    (orth : ∀ k l, k ≠ l → u.o.signs.back (b k) (x l) = x l)
    (lift : ∀ k, d.carry w g (u.word (b k)) = φ k (v k))
    (cover : ∀ e, d.p.positiveIndex (u.o.signs.back (d.lift w).l e) = i ↔ ∃ k, e = x k) :
    g * d.value w * (h • g)⁻¹ = MonoidHom.noncommPiCoprod φ comm v := by
  rw [R.value_eq hg]
  have law : u.o.signs.Section (fun k => d.t k.val) u.j u.word := d.law
  exact law.simple_factors R.based _ φ comm _ b x v hs hx orth lift
    (fun e => (d.flips w e).trans (cover e))

theorem adjacent (r : O → u.o.signs.AdjacentLifts u.G) (v v' : O → S)
    (orth : ∀ k l, k ≠ l → ∀ e, (r l).member e →
      u.o.signs.back (r k).a e = e ∧ u.o.signs.back (r k).b e = e)
    (left : ∀ k, d.carry w g (u.word (r k).a) = φ k (v k))
    (right : ∀ k, d.carry w g (u.word (r k).b) = φ k (v' k))
    (cover : ∀ e, d.p.positiveIndex (u.o.signs.back (d.lift w).l e) = i ↔ ∃ k, (r k).member e) :
    g * d.value w * (h • g)⁻¹ = MonoidHom.noncommPiCoprod φ comm (fun k => v k * v' k * v k) := by
  rw [R.value_eq hg]
  have law : u.o.signs.Section (fun k => d.t k.val) u.j u.word := d.law
  exact law.adjacent_factors R.based _ φ comm _ r v v' orth left right
    (fun e => (d.flips w e).trans (cover e))

end Normalized

/-- Diagonal evaluations of the individual commuting homomorphisms
multiply in the coefficient torus. -/
theorem diagonal (j : M →* J) (x : O → S) (v : O → M) (hv : ∀ k, φ k (x k) = j (v k)) :
    MonoidHom.noncommPiCoprod φ comm x = j (∏ k, v k) := by
  refine Eq.trans ?_ (congrArg j (Finset.noncommProd_eq_prod Finset.univ v))
  refine Eq.trans ?_ (Finset.map_noncommProd Finset.univ v (fun _ _ _ _ _ => Commute.all _ _) j).symm
  exact Finset.noncommProd_congr (s₁ := Finset.univ) (f := fun k => φ k (x k))
    (g := fun k => j (v k)) rfl (fun k _ => hv k)
    (fun _ _ _ _ h => comm h _ _)

end Langlands.Endoscopy.Weighted.AbsoluteWord.Projected
