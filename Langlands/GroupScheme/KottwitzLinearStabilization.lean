import Langlands.GroupScheme.KottwitzTraceReductionStatement

/-! # Linear stabilization by transferred binary forms -/

noncomputable section
universe u
namespace Langlands.GroupScheme.KottwitzHilbert

variable {K : Type u} [Field K]

def extendForm {X E : Type u} [Field E] [Algebra K E] (f : X → K) (l : E →ₗ[K] K)
    (d t : Eˣ) (p : X × (E × E)) : K :=
  f p.1 + l ((t : E) * (p.2.1 ^ 2 - (d : E) * p.2.2 ^ 2))

/-- Algebraic version of norm stabilization on possibly different spaces. -/
inductive LinearStabilization : {X Y : Type u} → [AddCommGroup X] → [Module K X] →
    [AddCommGroup Y] → [Module K Y] → ℕ → (X → K) → (Y → K) → Prop
  | isometry {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      {f : X → K} {g : Y → K} (e : X ≃ₗ[K] Y) (he : ∀ x, f x = g (e x)) :
      LinearStabilization 0 f g
  | step {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      {k : ℕ} {f : X → K} {g : Y → K} {E : Type u} [Field E] [Algebra K E]
      [FiniteDimensional K E] (l : E →ₗ[K] K) (hs : Function.Surjective l) (d t : Eˣ)
      (ht : ¬ ∃ x y : E, x ^ 2 - (d : E) * y ^ 2 = (t : E))
      (h : LinearStabilization k (extendForm f l d 1) (extendForm g l d t)) :
      LinearStabilization (k + 1) f g

namespace LinearStabilization

variable {V W X Y : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {r s : ℕ} {f : V → K} {g : W → K} {p : X → K} {q : Y → K}

theorem reparam (h : LinearStabilization r f g) (a : X ≃ₗ[K] V) (b : Y ≃ₗ[K] W) :
    LinearStabilization r (f ∘ a) (g ∘ b) := by
  induction h generalizing X Y with
  | isometry e he =>
    refine .isometry ((a.trans e).trans b.symm) (fun x => ?_)
    simp only [Function.comp_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he]
  | step l hs d t ht _ ih =>
    exact .step l hs d t ht (ih (a.prodCongr (.refl K _)) (b.prodCongr (.refl K _)))

private lemma prepend (h : LinearStabilization s p q) (e : V ≃ₗ[K] W) (he : ∀ v, f v = g (e v)) :
    LinearStabilization s (fun z : V × X => f z.1 + p z.2) (fun z : W × Y => g z.1 + q z.2) := by
  induction h with
  | isometry a ha => exact .isometry (e.prodCongr a) (fun z => congrArg₂ (· + ·) (he z.1) (ha z.2))
  | step l hs d t ht _ ih =>
    refine .step l hs d t ht ?_
    unfold extendForm
    simpa only [Function.comp_def, LinearEquiv.prodAssoc_apply, extendForm, add_assoc] using!
      ih.reparam (LinearEquiv.prodAssoc K V _ _) (LinearEquiv.prodAssoc K W _ _)

private def swapLast (K V X E : Type u) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E] :
    ((V × X) × E) ≃ₗ[K] ((V × E) × X) :=
  (LinearEquiv.prodAssoc K V X E).trans (((LinearEquiv.refl K V).prodCongr
    (LinearEquiv.prodComm K X E)).trans (LinearEquiv.prodAssoc K V E X).symm)

private lemma swapLast_apply {E : Type u} [AddCommGroup E] [Module K E] (z : (V × X) × E) :
    swapLast K V X E z = ((z.1.1, z.2), z.1.2) := rfl

theorem sum (h : LinearStabilization r f g) (h' : LinearStabilization s p q) :
    LinearStabilization (r+s) (fun z : V × X => f z.1 + p z.2) (fun z : W × Y => g z.1 + q z.2) := by
  induction h with
  | isometry e he => rw [zero_add]; exact h'.prepend e he
  | step l hs d t ht _ ih =>
    rw [Nat.succ_add]
    refine .step l hs d t ht ?_
    unfold extendForm
    simpa only [Function.comp_def, swapLast_apply, extendForm, add_right_comm] using
      ih.reparam (swapLast K _ X _) (swapLast K _ Y _)

theorem transfer {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]
    {A B : Type u} [AddCommGroup A] [Module L A] [AddCommGroup B] [Module L B]
    {a : A → L} {b : B → L} (h : LinearStabilization r a b)
    (l : L →ₗ[K] K) (hl : Function.Surjective l) :
    ∀ [Module K A] [Module K B] [IsScalarTower K L A] [IsScalarTower K L B],
    LinearStabilization r (l ∘ a) (l ∘ b) := by
  induction h with
  | isometry e he =>
    intro _ _ _ _
    exact .isometry (e.restrictScalars K) (fun x => congrArg l (he x))
  | @step X Y _ _ _ _ k f g E _ _ _ m hm d t ht _ ih =>
    intro _ _ _ _
    let : Algebra K E := Algebra.compHom E (algebraMap K L)
    have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
    have : FiniteDimensional K E := Module.Finite.trans L E
    refine .step (l.comp (m.restrictScalars K)) (hl.comp hm) d t ht ?_
    have h₁ := @ih (inferInstance : Module K (X × E × E))
      (inferInstance : Module K (Y × E × E)) inferInstance inferInstance
    unfold extendForm
    simpa only [Function.comp_def, extendForm, map_add, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply] using h₁

end LinearStabilization
end Langlands.GroupScheme.KottwitzHilbert
