import Langlands.Geometry.Perverse.PerverseOrthogonalityProof
import Langlands.Geometry.Perverse.FiniteLengthProof
import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Arithmetic realizations of geometric invariants in perverse degree -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u v
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- Geometric pullback of an arithmetic perverse sheaf, viewed as a complex. -/
def stablePull : Heart ℓ X.left ⥤ Db ℓ X.hom.geometricFiber :=
  (heart ℓ X.left).ι ⋙ pull ℓ X.hom.geometricFiberProj

private theorem stablePull_injective {A B : Heart ℓ X.left} {f g : A ⟶ B}
    (h : (stablePull ℓ X).map f = (stablePull ℓ X).map g) : f = g := by
  let P := pull ℓ X.hom.geometricFiberProj
  have : P.Additive := by unfold P pull; infer_instance
  apply (heart ℓ X.left).ι.map_injective
  apply sub_eq_zero.mp
  apply ((perverseOrthogonality k ℓ X 0 A.obj B.obj ⟨A.property.1⟩ ⟨B.property.2⟩).1 _).mp
  rw [P.map_sub]
  exact sub_eq_zero.mpr h

variable {Γ : Type v} [CommGroup Γ] {A : Heart ℓ X.left}

/-- The geometric image of `p` consists exactly of the invariants, with
factorization tested on maps from arbitrary geometric complexes. -/
def IsStableProjector (ρ : Γ →* End ((stablePull ℓ X).obj A)) (p : A ⟶ A) : Prop :=
  let e := (stablePull ℓ X).map p
  (∀ g, e ≫ (ρ g).asHom = e) ∧ ∀ (E : Db ℓ X.hom.geometricFiber) (j : E ⟶ _),
    (∀ g, j ≫ (ρ g).asHom = j) → j ≫ e = j

/-- Arithmetic summand realizing the geometric stable part in one degree. -/
def IsStableDegree (ρ : Γ →* End ((stablePull ℓ X).obj A)) (B : Heart ℓ X.left) : Prop :=
  ∃ r : Retract B A, IsStableProjector ℓ X ρ (r.r ≫ r.i)

variable {ℓ X} {ρ : Γ →* End ((stablePull ℓ X).obj A)}

private theorem IsStableProjector.absorb {p q : A ⟶ A}
    (hp : IsStableProjector ℓ X ρ p) (hq : IsStableProjector ℓ X ρ q) : p ≫ q = p := by
  apply stablePull_injective ℓ X
  rw [Functor.map_comp]
  exact hq.2 _ _ hp.1

/-- Splitting only the descended projector suffices. Individual group
elements need not act over the ground field. -/
theorem IsStableProjector.split {p : A ⟶ A} (hp : IsStableProjector ℓ X ρ p) :
    ∃ B, IsStableDegree ℓ X ρ B := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  let : IsIdempotentComplete (Heart ℓ X.left) :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).mpr
      (fun _ _ _ => inferInstance)
  obtain ⟨B, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split A p (hp.absorb hp)
  exact ⟨B, ⟨i, r, hir⟩, show IsStableProjector ℓ X ρ (r ≫ i) from hri.symm ▸ hp⟩

private theorem stable_comp {B C : Heart ℓ X.left} {r : Retract B A} {s : Retract C A}
    (hr : IsStableProjector ℓ X ρ (r.r ≫ r.i)) (hs : IsStableProjector ℓ X ρ (s.r ≫ s.i)) :
    (r.i ≫ s.r) ≫ (s.i ≫ r.r) = 𝟙 B := by
  have h := congrArg (fun t => r.i ≫ t ≫ r.r) (hr.absorb hs)
  simpa only [Category.assoc, r.retract_assoc, r.retract, Category.comp_id, Category.id_comp] using h

/-- Two arithmetic realizations of the same geometric invariants are
isomorphic before semisimplification. -/
theorem IsStableDegree.iso {B C : Heart ℓ X.left} (hB : IsStableDegree ℓ X ρ B)
    (hC : IsStableDegree ℓ X ρ C) : Nonempty (B ≅ C) := by
  obtain ⟨r, hr⟩ := hB
  obtain ⟨s, hs⟩ := hC
  exact ⟨⟨r.i ≫ s.r, s.i ≫ r.r, stable_comp hr hs, stable_comp hs hr⟩⟩

/-- Stable summands of the given arithmetic grading, for the specified
geometric finite quotient action in every degree. -/
def IsStableGrading (ℓ : ℕ) [Fact ℓ.Prime] (X : Over (Spec (.of k)))
    (K : ℤ → Heart ℓ X.left) {G : Type v} [CommGroup G] [Finite G]
    (σ : ∀ n, G →* End ((stablePull ℓ X).obj (K n))) (B : ℤ → Heart ℓ X.left) : Prop :=
  ∀ n, IsStableDegree ℓ X (σ n) (B n)

variable [Finite Γ] {K : ℤ → Heart ℓ X.left}
    {σ : ∀ n, Γ →* End ((stablePull ℓ X).obj (K n))}

/-- Degreewise descent of the invariant projectors gives an arithmetic
stable grading, without a splitting in the arithmetic derived category. -/
theorem exists_stableGrading (h : ∀ n, ∃ p, IsStableProjector ℓ X (σ n) p) :
    ∃ B, IsStableGrading ℓ X K σ B := by
  choose B hB using fun n => (h n).choose_spec.split
  exact ⟨B, hB⟩

/-- The arithmetic degrees are independent of the realizations. -/
theorem IsStableGrading.iso {B C : ℤ → Heart ℓ X.left}
    (hb : IsStableGrading ℓ X K σ B) (hc : IsStableGrading ℓ X K σ C) (n : ℤ) :
    Nonempty (B n ≅ C n) := (hb n).iso (hc n)

end Langlands.Ngo.Nonstandard
