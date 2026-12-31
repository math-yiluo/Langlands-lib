import Langlands.Ngo.Hitchin.BunDiagonal.TensorEquations

/-! # Equations for local sections on an affine chart -/

noncomputable section
universe u
open TensorProduct

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {k R P C : Type u} [Field k] [CommRing R] [Algebra k R]
  [CommRing P] [Algebra k P] [CommRing C] [Algebra k C]

lemma finite_equations {ι : Type*} {A : Type u} [Finite ι] [CommRing A] [Algebra k A]
    (x : ι → P ⊗[k] A) :
    ∃ I : Ideal P, I.FG ∧ ∀ {E : Type u} [CommRing E] [Algebra k E] (φ : P →ₐ[k] E),
      I ≤ RingHom.ker φ.toRingHom ↔ ∀ i, push A φ (x i) = 0 := by
  choose I hI he using fun i => tensor_equations (x i)
  refine ⟨⨆ i, I i, Submodule.fg_iSup I hI, fun φ => ?_⟩
  rw [iSup_le_iff]
  exact forall_congr' fun i => he i φ

/-- The coordinate map of a finitely presented affine scheme over an affine chart of
an $R$-family. -/
structure ChartRing (k R : Type u) [Field k] [CommRing R] [Algebra k R] where
  A : Type u
  [ringA : CommRing A]
  [algA : Algebra k A]
  B : Type u
  [ringB : CommRing B]
  r : R ⊗[k] A →+* B
  fp : r.FinitePresentation

attribute [instance] ChartRing.ringA ChartRing.algA ChartRing.ringB

namespace ChartRing
variable (F : ChartRing k R)

/-- A local section over the parameter map `c`, in coordinates. -/
structure Point (c : R →ₐ[k] C) where
  val : F.B →+* C ⊗[k] F.A
  over : ∀ a, val (F.r a) = push F.A c a

variable {F} {p : R →ₐ[k] P}

def Point.change (s : F.Point p) (φ : P →ₐ[k] C) : F.Point (φ.comp p) where
  val := (push F.A φ).toRingHom.comp s.val
  over a := by
    change push F.A φ (s.val (F.r a)) = _
    rw [s.over, push_comp]

variable (F)

/-- A choice of finite generators and relations for the chart. -/
structure Presentation where
  n : ℕ
  q : MvPolynomial (Fin n) (R ⊗[k] F.A) →+* F.B
  coeff : ∀ a, q (MvPolynomial.C a) = F.r a
  surj : Function.Surjective q
  fg : (RingHom.ker q).FG

lemma presented : Nonempty F.Presentation := by
  let : Algebra (R ⊗[k] F.A) F.B := F.r.toAlgebra
  have : Algebra.FinitePresentation (R ⊗[k] F.A) F.B := F.fp
  obtain ⟨n, q, hs, hf⟩ := Algebra.FinitePresentation.out (R := R ⊗[k] F.A) (A := F.B)
  exact ⟨⟨n, q.toRingHom, q.commutes, hs, hf⟩⟩

namespace Presentation
variable {F} (G : F.Presentation)

abbrev gen (i : Fin G.n) := G.q (MvPolynomial.X i)

lemma ext {c : R →ₐ[k] C} (s t : F.Point c) (h : ∀ i, s.val (G.gen i) = t.val (G.gen i)) :
    ∀ b, s.val b = t.val b := by
  have e : s.val.comp G.q = t.val.comp G.q := by
    apply MvPolynomial.ringHom_ext _ h
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, G.coeff, s.over, t.over]
  intro b
  obtain ⟨a, rfl⟩ := G.surj b
  exact DFunLike.congr_fun e a

lemma equations (p : R →ₐ[k] P) (t : Fin G.n → P ⊗[k] F.A) :
    ∃ I : Ideal P, I.FG ∧ ∀ {E : Type u} [CommRing E] [Algebra k E] (φ : P →ₐ[k] E),
      I ≤ RingHom.ker φ.toRingHom ↔
        ∃ s : F.Point (φ.comp p), ∀ i, s.val (G.gen i) = push F.A φ (t i) := by
  obtain ⟨S, hS⟩ := G.fg
  let w := MvPolynomial.eval₂Hom (push F.A p).toRingHom t
  obtain ⟨I, hI, he⟩ := finite_equations (k := k) (A := F.A) (fun a : S => w a)
  refine ⟨I, hI, ?_⟩
  intro E _ _ φ
  let w' := (push F.A φ).toRingHom.comp w
  have coeff (a) : w' (MvPolynomial.C a) = push F.A (φ.comp p) a := by
    change push F.A φ (MvPolynomial.eval₂Hom _ t (MvPolynomial.C a)) = _
    rw [MvPolynomial.eval₂Hom_C]
    exact push_comp p φ a
  have gen' (i) : w' (MvPolynomial.X i) = push F.A φ (t i) := by
    change push F.A φ (MvPolynomial.eval₂Hom _ t (MvPolynomial.X i)) = _
    rw [MvPolynomial.eval₂Hom_X']
  have cond : I ≤ RingHom.ker φ.toRingHom ↔ RingHom.ker G.q ≤ RingHom.ker w' := by
    rw [he, ← hS, Submodule.span_le]
    exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.property⟩
  rw [cond]
  constructor
  · intro h
    let v := G.q.liftOfSurjective G.surj ⟨w', h⟩
    have hv (a) : v (G.q a) = w' a := RingHom.liftOfSurjective_comp_apply ..
    have ov (a) : v (F.r a) = push F.A (φ.comp p) a := by rw [← G.coeff, hv, coeff]
    exact ⟨⟨v, ov⟩, fun i => (hv _).trans (gen' i)⟩
  · rintro ⟨s, hs⟩
    have e : s.val.comp G.q = w' := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply, G.coeff, s.over, coeff]
      · exact fun i => (hs i).trans (gen' i).symm
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [← e, RingHom.comp_apply, ha, map_zero]

end Presentation

lemma agreement (s t : F.Point p) :
    ∃ I : Ideal P, I.FG ∧ ∀ {E : Type u} [CommRing E] [Algebra k E] (φ : P →ₐ[k] E),
      I ≤ RingHom.ker φ.toRingHom ↔ ∀ b, push F.A φ (s.val b) = push F.A φ (t.val b) := by
  obtain ⟨G⟩ := F.presented
  obtain ⟨I, hI, he⟩ := finite_equations (fun i => s.val (G.gen i) - t.val (G.gen i))
  refine ⟨I, hI, ?_⟩
  intro E _ _ φ
  simp only [he, map_sub, sub_eq_zero]
  exact ⟨G.ext (s.change φ) (t.change φ), fun h i => h _⟩

end ChartRing
end Langlands.Ngo.Hitchin.BunDiagonal
