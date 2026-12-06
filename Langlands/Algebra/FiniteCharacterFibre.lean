import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # Character fibres of a finite algebra map -/

set_option autoImplicit false

namespace Langlands.Algebra

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Characters on the target of an algebra map with prescribed values on the source. -/
def characterFibre (p : A →ₐ[k] B) (κ : A → k) : Set (B →ₐ[k] k) :=
  {ζ | ∀ a, ζ (p a) = κ a}

private theorem finite_characterFibre_of_algHom (p : A →ₐ[k] B) (hp : p.Finite)
    (κ : A →ₐ[k] k) : (characterFibre p κ).Finite := by
  classical
  let _ : Algebra A B := p.toRingHom.toAlgebra
  let hfin : Module.Finite A B := hp
  let _ : Module.Finite A B := hfin
  obtain ⟨m, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfin.fg_top
  have hP (i : Fin m) : ∃ q : Polynomial A, q.Monic ∧ Polynomial.aeval (f i) q = 0 :=
    IsIntegral.of_finite A (f i)
  choose q hmonic hroot using hP
  let roots (i : Fin m) := ((q i).map κ.toRingHom).roots.toFinset
  let values (ζ : characterFibre p κ) (i : Fin m) : roots i := ⟨ζ.1 (f i), by
    change ζ.1 (f i) ∈ ((q i).map κ.toRingHom).roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((hmonic i).map κ.toRingHom).ne_zero]
    have hcomp : (algebraMap k k).comp κ.toRingHom = ζ.1.toRingHom.comp (algebraMap A B) := by
      ext a
      exact (ζ.2 a).symm
    have hmap := Polynomial.map_aeval_eq_aeval_map hcomp (q i) (f i)
    rw [hroot i, map_zero] at hmap
    simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hmap.symm⟩
  have hinj : Function.Injective values := by
    intro ζ η he
    apply Subtype.ext
    ext b
    have hb : b ∈ Submodule.span A (Set.range f) := hf.symm ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact congrArg Subtype.val (congrFun he i)
    | zero => simp
    | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
    | smul a b hb ih =>
      change ζ.1 (p a * b) = η.1 (p a * b)
      rw [map_mul, map_mul, ζ.2, η.2, ih]
  exact Set.finite_coe_iff.mp (Finite.of_injective values hinj)

/-- A finite algebra map has finitely many scalar characters extending any prescribed
function on the source. -/
theorem finite_characterFibre (p : A →ₐ[k] B) (hp : p.Finite) (κ : A → k) :
    (characterFibre p κ).Finite := by
  by_cases h : (characterFibre p κ).Nonempty
  · obtain ⟨ζ, hζ⟩ := h
    have he : κ = ζ.comp p := funext fun a => (hζ a).symm
    rw [he]
    exact finite_characterFibre_of_algHom p hp (ζ.comp p)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty

end Langlands.Algebra
