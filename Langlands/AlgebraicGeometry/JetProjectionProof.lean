import Langlands.AlgebraicGeometry.AffineArc
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-! # Truncation of affine jet schemes -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open Langlands.AlgebraicGeometry (schemeCodim)

namespace Langlands.AffineJet

/-- The prime obtained by adjoining finitely many variables lies over the original
prime and has the same height. -/
private theorem extend_C {R : Type*} [CommRing R] [IsNoetherianRing R]
    (ι : Type*) [Finite ι] (p : Ideal R) [p.IsPrime] :
    (p.map (C : R →+* MvPolynomial ι R)).IsPrime ∧
    (p.map (C : R →+* MvPolynomial ι R)).comap C = p ∧
    (p.map (C : R →+* MvPolynomial ι R)).height = p.height := by
  have hp : (p.map (C : R →+* MvPolynomial ι R)).IsPrime := by
    have hk := MvPolynomial.ker_map (σ := ι) (Ideal.Quotient.mk p)
    rw [Ideal.mk_ker] at hk
    rw [← hk]
    exact RingHom.ker_isPrime _
  have hc : (p.map (C : R →+* MvPolynomial ι R)).comap C = p := by
    refine le_antisymm (fun r hr => ?_) Ideal.le_comap_map
    rw [Ideal.mem_comap, MvPolynomial.mem_map_C_iff] at hr
    simpa only [coeff_zero_C] using hr 0
  refine ⟨hp, hc, ?_⟩
  have : (p.map (C : R →+* MvPolynomial ι R)).LiesOver p := ⟨hc.symm⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p, MvPolynomial.algebraMap_eq,
    Ideal.map_quotient_self, Ideal.height_bot, add_zero]

/-- Renaming along an injection adjoins the variables outside its range. -/
private theorem rename_factor {σ τ : Type*} (k : Type*) [Field k]
    {i : σ → τ} (hi : Function.Injective i) :
    ∃ e : MvPolynomial (↥((Set.range i)ᶜ : Set τ)) (MvPolynomial σ k) ≃+* MvPolynomial τ k,
      (rename (R := k) i).toRingHom = e.toRingHom.comp C := by
  classical
  let ι := ↥((Set.range i)ᶜ : Set τ)
  let a : ι ⊕ σ ≃ τ := ((Equiv.sumComm ι σ).trans
    (Equiv.sumCongr (Equiv.ofInjective i hi) (Equiv.refl ι))).trans
      (Equiv.Set.sumCompl (Set.range i))
  have ha (x : σ) : a (.inr x) = i x := rfl
  refine ⟨((sumAlgEquiv k ι σ).symm.trans (renameEquiv k a)).toRingEquiv, ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro x
    simp [ha]

/-- Extension of primes of unchanged height suffices to compare the two infima.
Any prime above a point contains the extension of that point's ideal. -/
private theorem codim_spec {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : ∀ (p : Ideal R), p.IsPrime →
      (p.map f).IsPrime ∧ (p.map f).comap f = p ∧ (p.map f).height = p.height)
    (Z : Set (Spec (CommRingCat.of R))) :
    schemeCodim (Spec.map (CommRingCat.ofHom f) ⁻¹' Z) = schemeCodim Z := by
  unfold schemeCodim
  apply le_antisymm
  · refine le_iInf₂ fun x hx => ?_
    obtain ⟨hp, hc, hh⟩ := hf x.asIdeal x.isPrime
    let y : Spec (CommRingCat.of S) := (⟨x.asIdeal.map f, hp⟩ : PrimeSpectrum S)
    have hy : Spec.map (CommRingCat.ofHom f) y = x := PrimeSpectrum.ext hc
    refine iInf₂_le_of_le y (show Spec.map (CommRingCat.ofHom f) y ∈ Z from hy.symm ▸ hx) ?_
    rw [← idealHeight_eq_coheight, ← idealHeight_eq_coheight]
    exact hh.le
  · refine le_iInf₂ fun y hy => ?_
    refine iInf₂_le_of_le (Spec.map (CommRingCat.ofHom f) y) hy ?_
    rw [← idealHeight_eq_coheight, ← idealHeight_eq_coheight]
    change (y.asIdeal.comap f).height ≤ y.asIdeal.height
    have : y.asIdeal.IsPrime := y.isPrime
    rw [← (hf (y.asIdeal.comap f) inferInstance).2.2]
    exact Ideal.height_mono Ideal.map_comap_le

/-- Jet projection is flat, forgets the higher coordinates on points, and
preserves the codimension of every locus under inverse image. -/
theorem jetProjection : JetProjectionStatement := by
  intro k J _ _ M N h
  let i : J × Fin M → J × Fin N := Prod.map id (Fin.castLE h)
  have hi : Function.Injective i := Function.injective_id.prodMap (Fin.castLE_injective h)
  obtain ⟨e, he⟩ := rename_factor k hi
  refine ⟨Flat.SpecMap_iff.mpr ?_, ?_, ?_⟩
  · change RingHom.Flat (rename (R := k) i).toRingHom
    rw [he]
    refine RingHom.Flat.comp ?_ (.of_bijective e.bijective)
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · intro K _ φ z
    apply PrimeSpectrum.ext
    ext p
    change eval₂Hom φ z (rename i p) = 0 ↔ eval₂Hom φ (z ∘ i) p = 0
    rw [eval₂Hom_rename]
  · intro Z
    refine codim_spec (rename (R := k) i).toRingHom ?_ Z
    intro p hp
    rw [he, ← Ideal.map_map, ← Ideal.comap_comap,
      Ideal.comap_map_of_bijective e.toRingHom e.bijective]
    obtain ⟨hP, hc, hh⟩ := extend_C (↥((Set.range i)ᶜ : Set (J × Fin N))) p
    exact ⟨Ideal.map_isPrime_of_equiv e, hc, (e.height_map _).trans hh⟩

end Langlands.AffineJet
