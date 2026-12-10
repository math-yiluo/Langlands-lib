import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Idempotents

/-! # Projecting to a central character of a finite-dimensional algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra

private theorem exists_characterIdempotent {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] [IsArtinianRing B] (χ : B →ₐ[k] k) :
    ∃ e : B, IsIdempotentElem e ∧ χ e = 1 ∧
      ∀ a : B, χ a = 0 → IsNilpotent (a * e) := by
  classical
  have hχ : Function.Surjective χ := fun a => ⟨algebraMap k B a, χ.commutes a⟩
  let m : MaximalSpectrum B :=
    ⟨RingHom.ker χ.toRingHom, RingHom.ker_isMaximal_of_surjective χ.toRingHom hχ⟩
  let f := Ideal.Quotient.mk (nilradical B)
  let E := IsArtinianRing.quotNilradicalEquivPi B
  let sel : ∀ i : MaximalSpectrum B, B ⧸ i.asIdeal := fun i => if i = m then 1 else 0
  have hsel : IsIdempotentElem sel := by
    change sel * sel = sel
    funext i
    by_cases hi : i = m <;> simp [sel, hi]
  obtain ⟨e, he, hequot⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f
    (fun x hx => mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx)))
    (E.symm sel) (Ideal.Quotient.mk_surjective _) (hsel.map E.symm)
  have hecoord (i : MaximalSpectrum B) : Ideal.Quotient.mk i.asIdeal e = sel i := by
    change E (f e) i = sel i
    rw [hequot, E.apply_symm_apply]
  have hχe : χ e = 1 := by
    have h : Ideal.Quotient.mk m.asIdeal e = Ideal.Quotient.mk m.asIdeal 1 := by
      simpa [sel] using hecoord m
    have hmem : e - 1 ∈ RingHom.ker χ.toRingHom := Ideal.Quotient.eq.mp h
    have hz := RingHom.mem_ker.mp hmem
    change χ (e - 1) = 0 at hz
    simpa only [map_sub, map_one, sub_eq_zero] using hz
  refine ⟨e, he, hχe, fun a ha => mem_nilradical.mp ?_⟩
  rw [IsArtinianRing.nilradical_eq_iInf, Submodule.mem_iInf]
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul, hecoord]
  by_cases hi : i = m
  · subst i
    have hz : Ideal.Quotient.mk m.asIdeal a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ha)
    rw [hz, zero_mul]
  · simp [sel, hi]

private theorem characterIdempotent_eq_zero {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] {χ ψ : B →ₐ[k] k} (hψ : ψ ≠ χ) {e : B}
    (he : ∀ a : B, χ a = 0 → IsNilpotent (a * e)) : ψ e = 0 := by
  by_contra hn
  apply hψ
  ext a
  have ha : χ (a - algebraMap k B (χ a)) = 0 := by simp
  obtain ⟨n, hn'⟩ := he _ ha
  have h := congrArg ψ hn'
  simp only [map_pow, map_mul, map_zero, map_sub, AlgHom.commutes] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (eq_zero_of_pow_eq_zero h)).resolve_right hn)

/-- The joint generalized eigenspace for an algebra character. -/
def characterPrimarySubmodule {k A V : Type*} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) (χ : A →ₐ[k] k) :
    Submodule k V :=
  ⨅ a : A, (ρ a).maxGenEigenspace (χ a)

/-- A commutative algebra acting through a finite-dimensional image supplies a
projector to the joint generalized eigenspace of a character. The same element can
be chosen to vanish at any given finite family of other characters. -/
theorem exists_characterProjector_of_finiteDimensional_range
    {k A V ι : Type*} [Field k] [CommRing A] [Algebra k A] [AddCommGroup V] [Module k V]
    [Finite ι] (ρ : A →ₐ[k] Module.End k V) (χ : A →ₐ[k] k) (ψ : ι → A →ₐ[k] k)
    (hρ : FiniteDimensional k ρ.range) :
    ∃ e : A, IsIdempotentElem (ρ e) ∧ χ e = 1 ∧
      LinearMap.range (ρ e) = characterPrimarySubmodule ρ χ ∧
      ∀ i : ι, ψ i ≠ χ → ψ i e = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  let C := ρ.range × (k × (ι → k))
  let Φ : A →ₐ[k] C := ρ.rangeRestrict.prod (χ.prod (AlgHom.pi ψ))
  let I := RingHom.ker Φ.toRingHom
  let B := A ⧸ I
  let q : A →ₐ[k] B := Ideal.Quotient.mkₐ k I
  let j : B →ₐ[k] C := Ideal.kerLiftAlg Φ
  let ρB : B →ₐ[k] Module.End k V := ρ.range.val.comp ((AlgHom.fst k _ _).comp j)
  let s : B →ₐ[k] (k × (ι → k)) := (AlgHom.snd k _ _).comp j
  let χB : B →ₐ[k] k := (AlgHom.fst k _ _).comp s
  let ψB (i : ι) : B →ₐ[k] k :=
    (Pi.evalAlgHom k (fun _ : ι => k) i).comp ((AlgHom.snd k _ _).comp s)
  have hρq (a : A) : ρB (q a) = ρ a := rfl
  have hχq (a : A) : χB (q a) = χ a := rfl
  have hψq (i : ι) (a : A) : ψB i (q a) = ψ i a := rfl
  let : FiniteDimensional k B := FiniteDimensional.of_injective j.toLinearMap
    (Ideal.kerLiftAlg_injective Φ)
  let : IsArtinianRing B := isArtinian_of_tower k (inferInstance : IsArtinian k B)
  obtain ⟨eB, heB, hχB, hnil⟩ := exists_characterIdempotent χB
  obtain ⟨e, he⟩ := Ideal.Quotient.mkₐ_surjective k I eB
  change q e = eB at he
  have hχ : χ e = 1 := by rw [← hχq, he, hχB]
  have hidem : IsIdempotentElem (ρ e) := by rw [← hρq, he]; exact heB.map ρB
  refine ⟨e, hidem, hχ, ?_, ?_⟩
  · ext v
    simp only [characterPrimarySubmodule, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
    constructor
    · rintro ⟨w, rfl⟩ a
      let a₀ := a - algebraMap k A (χ a)
      have hzero : χB (q a₀) = 0 := by rw [hχq]; simp [a₀]
      have hshift : ρ a₀ = ρ a - χ a • 1 := by
        rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      obtain ⟨n, hn⟩ := (hnil (q a₀) hzero).map ρB
      rw [map_mul, hρq, ← he, hρq] at hn
      have hsucc : (ρ a₀ * ρ e) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
      have hc : Commute (ρ a₀) (ρ e) := (Commute.all a₀ e).map ρ
      rw [hc.mul_pow, hidem.pow_succ_eq] at hsucc
      exact ⟨n + 1, by rw [← hshift, ← Module.End.mul_apply, hsucc, LinearMap.zero_apply]⟩
    · intro hv
      obtain ⟨n, hn⟩ := hv (1 - e)
      simp only [map_sub, map_one, hχ, sub_self, zero_smul, sub_zero] at hn
      refine ⟨v, ?_⟩
      cases n with
      | zero => rw [pow_zero, Module.End.one_apply] at hn; rw [hn, map_zero]
      | succ n =>
        rw [hidem.one_sub.pow_succ_eq, LinearMap.sub_apply, Module.End.one_apply,
          sub_eq_zero] at hn
        exact hn.symm
  · intro i hi
    have hne : ψB i ≠ χB := fun h =>
      hi (AlgHom.ext fun a => (hψq i a).symm.trans ((AlgHom.congr_fun h (q a)).trans (hχq a)))
    rw [← hψq, he]
    exact characterIdempotent_eq_zero hne hnil

end Langlands.Algebra
