import Mathlib.Data.Fintype.Sigma
import Langlands.Ngo.Hitchin.BunDiagonal.ChartEquations

/-! # A universal tuple of chart sections for prescribed coefficient spaces -/

noncomputable section
universe u
open TensorProduct

set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.BunDiagonal.ChartRing

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {ι : Type u} (F : ι → ChartRing k R) (M : ∀ i, (F i).B → Submodule k (F i).A)

/-- A tuple determined by specialization, to which every bounded tuple admits a
classifying map. The bound is required only in the existence property. -/
structure Universal (ok : ∀ {C : Type u} [CommRing C] [Algebra k C] {c : R →ₐ[k] C},
    (∀ i, (F i).Point c) → Prop := fun _ => True) where
  D : Type u
  [ring : CommRing D]
  [alg : Algebra k D]
  d : R →ₐ[k] D
  fp : d.toRingHom.FinitePresentation
  point : ∀ i, (F i).Point d
  unique : ∀ {C : Type u} [CommRing C] [Algebra k C] (φ ψ : D →ₐ[k] C),
    φ.comp d = ψ.comp d →
    (∀ i b, push (F i).A φ ((point i).val b) = push (F i).A ψ ((point i).val b)) → φ = ψ
  classify : ∀ {C : Type u} [CommRing C] [Algebra k C] (c : R →ₐ[k] C)
    (s : ∀ i, (F i).Point c), ok s → (∀ i b (p : C →ₗ[k] k), probe p ((s i).val b) ∈ M i b) →
    ∃ φ : D →ₐ[k] C, φ.comp d = c ∧ ∀ i b, push (F i).A φ ((point i).val b) = (s i).val b

attribute [instance] Universal.ring Universal.alg

variable {F}

private lemma points_ext {H : ChartRing k R} (G : H.Presentation)
    {C P : Type u} [CommRing C] [Algebra k C] [CommRing P] [Algebra k P]
    {c : R →ₐ[k] C} {p : R →ₐ[k] P} (s : H.Point c) (t : H.Point p)
    (φ : P →ₐ[k] C) (h : φ.comp p = c)
    (e : ∀ j, push H.A φ (t.val (G.gen j)) = s.val (G.gen j)) :
    ∀ b, push H.A φ (t.val b) = s.val b := by
  subst c
  exact G.ext (t.change φ) s e

private def specialize {σ C : Type u} [CommRing C] [Algebra k C]
    (c : R →ₐ[k] C) (v : σ → C) : MvPolynomial σ R →ₐ[k] C where
  toRingHom := MvPolynomial.eval₂Hom c.toRingHom v
  commutes' a := by
    change MvPolynomial.eval₂Hom c.toRingHom v (MvPolynomial.C (algebraMap k R a)) = _
    rw [MvPolynomial.eval₂Hom_C]
    exact c.commutes a

lemma quotient_fp {P : Type u} [CommRing P] [Algebra k P] {p : R →ₐ[k] P}
    (hp : p.toRingHom.FinitePresentation) {I : Ideal P} (hi : I.FG) :
    ((Ideal.Quotient.mkₐ k I).comp p).toRingHom.FinitePresentation := by
  refine RingHom.FinitePresentation.comp (f := p.toRingHom)
    (g := (Ideal.Quotient.mkₐ k I).toRingHom) ?_ hp
  exact RingHom.FinitePresentation.of_surjective _ (Ideal.Quotient.mkₐ_surjective k I)
    (by rwa [show RingHom.ker (Ideal.Quotient.mkₐ k I).toRingHom = I from
      Ideal.Quotient.mkₐ_ker k I])

variable (F)
lemma universal [Finite ι] (hM : ∀ i b, Module.Finite k (M i b)) :
    Nonempty (Universal F M) := by
  classical
  let G (i) := (F i).presented.some
  let N (i) (j) := M i ((G i).gen j)
  have (i) (j) : Module.Finite k (N i j) := hM i _
  let σ := Σ i, Σ j, Slot (N i j)
  let P := MvPolynomial σ R
  let p : R →ₐ[k] P := IsScalarTower.toAlgHom k R P
  let t (i) (j) : P ⊗[k] (F i).A :=
    combine (N i j) fun l => MvPolynomial.X (R := R) (σ := σ) ⟨i, j, l⟩
  choose I hI he using fun i => (G i).equations p (t i)
  let J := ⨆ i, I i
  let q := Ideal.Quotient.mkₐ k J
  have hk (i) : I i ≤ RingHom.ker q.toRingHom := by
    rw [show RingHom.ker q.toRingHom = J from Ideal.Quotient.mkₐ_ker k J]
    exact le_iSup I i
  choose u hu using fun i => (he i q).mp (hk i)
  have hp : p.toRingHom.FinitePresentation := by
    change (algebraMap R (MvPolynomial σ R)).FinitePresentation
    rw [RingHom.finitePresentation_algebraMap]
    let : Fintype ι := Fintype.ofFinite _
    have : Finite σ := by unfold σ; exact Finite.of_fintype _
    exact Algebra.FinitePresentation.mvPolynomial R R σ
  refine ⟨⟨P ⧸ J, q.comp p, quotient_fp hp (Submodule.fg_iSup I hI), u, ?_, ?_⟩⟩
  · intro C _ _ φ ψ h h'
    have e (i) (j) := h' i ((G i).gen j)
    have ex (i) (j) (l : Slot (N i j)) :
        φ (q (MvPolynomial.X (σ := σ) ⟨i, j, l⟩)) = ψ (q (MvPolynomial.X (σ := σ) ⟨i, j, l⟩)) := by
      have a := e i j
      rw [hu, push_comp, push_comp] at a
      unfold t at a
      rw [push_combine, push_combine] at a
      exact congrFun (combine_injective (N i j) a) l
    have eq : (φ.comp q).toRingHom = (ψ.comp q).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · exact fun a => DFunLike.congr_fun h a
      · rintro ⟨i, j, l⟩
        exact ex i j l
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J x
    exact DFunLike.congr_fun eq a
  · intro C _ _ c s _ hs
    choose v hv using fun i j => exists_combine (N i j) ((s i).val ((G i).gen j)) (hs i _)
    let f : P →ₐ[k] C := specialize c (fun z : σ => v z.1 z.2.1 z.2.2)
    have ef : f.comp p = c := AlgHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ a
    have ev (i) (j) : push (F i).A f (t i j) = (s i).val ((G i).gen j) := by
      unfold t
      rw [push_combine, ← hv i j]
      congr 1
      funext l
      exact MvPolynomial.eval₂Hom_X' _ _ _
    have hj : J ≤ RingHom.ker f.toRingHom := by
      refine iSup_le fun i => (he i f).mpr ?_
      rw [ef]
      exact ⟨s i, fun j => (ev i j).symm⟩
    let φ := Ideal.Quotient.liftₐ J f (fun _ ha => hj ha)
    have hφ : φ.comp q = f := Ideal.Quotient.liftₐ_comp J f _
    have hd : φ.comp (q.comp p) = c := (congrArg (fun g : P →ₐ[k] C => g.comp p) hφ).trans ef
    refine ⟨φ, hd, fun i => points_ext (G i) (s i) (u i) φ hd ?_⟩
    intro j
    rw [hu, push_comp, hφ, ev]

end Langlands.Ngo.Hitchin.BunDiagonal.ChartRing
