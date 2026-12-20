import Langlands.Ngo.Hitchin.NeutralBoundary
import Mathlib.Algebra.Exact.Basic

/-! # Character descent across the local and global boundaries -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Multiplicative
open scoped CategoryTheory.Obj
universe u

namespace Langlands.Ngo.Hitchin

section
variable {N P : Type*} [AddCommGroup N] [AddCommGroup P]
  {C T H G : Type*} [CommGroup C] [Group T] [Group H] [Group G]
  {A : Type*} [CommGroup A]

/-- A local boundary `δ` with its exact quotient `p`, compared with a global
boundary `b`. Cocharacters map by `l` locally and `q` globally. On a lift of
a local boundary value, the global class must be the boundary of its label. -/
structure BoundaryComparison (q : N →+ P) (b : Additive C →+ P)
    (c : T → C) (δ : T →* H) (l : Multiplicative N →* H) (p : H →* G) : Prop where
  labels : Function.Surjective c
  lifts : Function.Surjective l
  quotient : Function.Surjective p
  exact : Function.MulExact δ p
  agrees : ∀ (t : T) (n : N), l (ofAdd n) = δ t → q n = b (Additive.ofMul (c t))

private theorem descends_iff {U V : Type*} [Group U] [Group V]
    (p : U →* V) (hp : Function.Surjective p) (χ : U →* A) :
    (∃! ψ : V →* A, ψ.comp p = χ) ↔ p.ker ≤ χ.ker := by
  constructor
  · rintro ⟨ψ, rfl, _⟩ x hx
    exact (congrArg ψ (MonoidHom.mem_ker.mp hx)).trans (map_one ψ)
  · intro h
    let ψ := p.liftOfSurjective hp ⟨χ, h⟩
    have he : ψ.comp p = χ := p.liftOfRightInverse_comp _ _ ⟨χ, h⟩
    refine ⟨ψ, he, fun φ hφ => MonoidHom.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hp y
    exact DFunLike.congr_fun (hφ.trans he.symm) x

theorem BoundaryComparison.dual {q : N →+ P} {b : Additive C →+ P}
    {c : T → C} {δ : T →* H} {l : Multiplicative N →* H} {p : H →* G}
    (d : BoundaryComparison q b c δ l p) (χ : Multiplicative P →* A) :
    b.range ≤ χ.toAdditiveRight.ker ↔
      ∃! ψ : G →* A, ψ.comp (p.comp l) = χ.comp q.toMultiplicative := by
  rw [descends_iff (p.comp l) (d.quotient.comp d.lifts)]
  constructor
  · intro hb n hn
    obtain ⟨t, ht⟩ := (d.exact (l n)).mp hn
    exact hb ⟨_, (d.agrees t n.toAdd ht.symm).symm⟩
  · rintro h _ ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := d.labels x.toMul
    obtain ⟨n, hn⟩ := d.lifts (δ t)
    have he := d.agrees t n.toAdd hn
    rw [ht, ofMul_toMul] at he
    rw [← he]
    exact h (show n ∈ (p.comp l).ker from (d.exact (l n)).mpr ⟨t, hn.symm⟩)

end

namespace NeutralKernel.Support

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  {J K : CommGroupScheme X.left} {i : J ⟶ K} [IsAffineHom K.X.hom] [Smooth K.X.hom]
  (D : Support (X := X) K) (h : NeutralInclusion i)
  [IrreducibleSpace X.left] [NoetherianSpace X.left]
  {N : Type*} [AddCommGroup N] {A : Type*} [CommGroup A]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A character of the neutral-model components descends to the full model
exactly when it kills every individual boundary. -/
theorem descends_iff_boundaries :
    letI := h.affine
    letI := h.smooth
    ∀ χ : Multiplicative (picardComponents X J) →* A,
      (∃! ψ : Multiplicative (picardComponents X K) →* A,
        ψ.comp (h.componentMap X).toMultiplicative = χ) ↔
      ∀ v : D.bad, (D.localBoundary h v).range ≤ χ.toAdditiveRight.ker := by
  let := h.affine
  let := h.smooth
  intro χ
  have hs := (h.surjective_finite_kernel neutralReductionStatement).1
  have hm : Function.Surjective (h.componentMap X).toMultiplicative := by
    intro y
    obtain ⟨x, hx⟩ := hs y.toAdd
    exact ⟨ofAdd x, congrArg ofAdd hx⟩
  rw [descends_iff _ hm, ← iSup_le_iff, ← D.ker_eq_iSup h]
  exact ⟨fun a x hx => a (show ofAdd x ∈ (h.componentMap X).toMultiplicative.ker from hx),
    fun a x hx => a (show x.toAdd ∈ (h.componentMap X).ker from hx)⟩

/-- On cocharacters the full dual image is the intersection of the neutral
dual image with the inverse images of the local dual images. Multiple branches
may lie over each exceptional point. -/
theorem dualImage_iff {B : Type*} (v : B → D.bad) (hv : Function.Surjective v)
    {T H G : B → Type*} [∀ a, Group (T a)] [∀ a, Group (H a)] [∀ a, Group (G a)]
    (c : ∀ a, T a → D.C (v a)) (δ : ∀ a, T a →* H a)
    (l : ∀ a, Multiplicative N →* H a) (p : ∀ a, H a →* G a) :
    letI := h.affine
    letI := h.smooth
    ∀ q : N →+ picardComponents X J,
    (∀ a, BoundaryComparison q (D.localBoundary h (v a)) (c a) (δ a) (l a) (p a)) →
    ∀ κ : Multiplicative N →* A,
    (∃ ψ : Multiplicative (picardComponents X K) →* A,
      ψ.comp ((h.componentMap X).comp q).toMultiplicative = κ) ↔
    (∃ χ : Multiplicative (picardComponents X J) →* A, χ.comp q.toMultiplicative = κ) ∧
      ∀ a, ∃! ψ : G a →* A, ψ.comp ((p a).comp (l a)) = κ := by
  let := h.affine
  let := h.smooth
  intro q d κ
  constructor
  · rintro ⟨ψ, rfl⟩
    let χ := ψ.comp (h.componentMap X).toMultiplicative
    refine ⟨⟨χ, rfl⟩, fun a => ((d a).dual χ).mp ?_⟩
    rintro _ ⟨x, rfl⟩
    have he : D.localBoundary h (v a) x ∈ (h.componentMap X).ker := by
      rw [D.ker_eq_iSup h]
      exact (le_iSup (fun w => (D.localBoundary h w).range) (v a)) ⟨x, rfl⟩
    exact (congrArg (fun y => ψ (ofAdd y)) (AddMonoidHom.mem_ker.mp he)).trans (map_one ψ)
  · rintro ⟨⟨χ, rfl⟩, hlocal⟩
    have hb : ∀ w, (D.localBoundary h w).range ≤ χ.toAdditiveRight.ker := by
      intro w
      obtain ⟨a, rfl⟩ := hv w
      exact ((d a).dual χ).mpr (hlocal a)
    obtain ⟨ψ, he, _⟩ := (D.descends_iff_boundaries h χ).mpr hb
    exact ⟨ψ, congrArg (fun φ => MonoidHom.comp φ q.toMultiplicative) he⟩

end NeutralKernel.Support
end Langlands.Ngo.Hitchin
