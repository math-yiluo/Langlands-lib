import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof

/-! # Changes of character restricted to regular centralizers -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- A nontrivial additive character that is trivial on all multiples of `a` forces `a = 0`. -/
theorem eq_zero_of_complex_mul_eq_one (ψ : UnitaryAdditiveCharacter F) {a : F}
    (h : ∀ f : F, ψ.complex (f * a) = 1) : a = 0 := by
  by_contra ha
  apply ψ.nontrivial
  ext t
  have := h (t * a⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ ha, mul_one, UnitaryAdditiveCharacter.complex_apply] at this
  simpa using this

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- Two values with the same character value differ by a value with character one. -/
theorem complex_sub_eq_one (ψ : UnitaryAdditiveCharacter F) {a b : F}
    (h : ψ.complex a = ψ.complex b) : ψ.complex (a - b) = 1 := by
  rw [AddChar.map_sub_eq_div, h, div_self]
  rw [UnitaryAdditiveCharacter.complex_apply]
  exact Circle.coe_ne_zero _

variable {G S : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom]
  {ψ ψ' : UnitaryAdditiveCharacter F}

/-- On a regular centralizer an equivalence intertwining both pairs of forms intertwines
the two linear changes of character, wherever both preserve the centralizers. -/
theorem cartan_intertwine (P : Kernel G ψ) (P' : Kernel G ψ') (R : Kernel S ψ) (R' : Kernel S ψ')
    (τ : Space G ≃ₗ[F] Space G) (τS : Space S ≃ₗ[F] Space S)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hτS : ∀ v w, ψ'.complex (R'.pairing.form v w) = ψ.complex (R.pairing.form v (τS w)))
    {x : Space G} {z : Space S} (hz : Regular S z) (e : Cartan G x ≃ₗ[F] Cartan S z)
    (he : ∀ v w, R.pairing.form (e v).val (e w).val = P.pairing.form v.val w.val)
    (he' : ∀ v w, R'.pairing.form (e v).val (e w).val = P'.pairing.form v.val w.val)
    (v : Cartan G x) (hv : τ v.val ∈ Cartan G x) (hvS : τS (e v).val ∈ Cartan S z) :
    (e ⟨τ v.val, hv⟩).val = τS (e v).val := by
  set d : Cartan S z := e ⟨τ v.val, hv⟩ - ⟨τS (e v).val, hvS⟩ with hd
  have horth : ∀ u : Cartan S z, R.pairing.form u.val d.val = 0 := by
    intro u
    apply eq_zero_of_complex_mul_eq_one ψ
    intro f
    set w := e.symm (f • u) with hw
    have hew : (e w).val = f • u.val := by rw [hw, e.apply_symm_apply]; rfl
    have h1 : ψ.complex (R.pairing.form (e w).val (e ⟨τ v.val, hv⟩).val) =
        ψ.complex (R.pairing.form (e w).val (τS (e v).val)) := by
      rw [he, ← hτ, ← he', ← hτS]
    have h2 := complex_sub_eq_one ψ h1
    rw [← LinearMap.map_sub, hew] at h2
    have hdv : d.val = (e ⟨τ v.val, hv⟩).val - τS (e v).val := by rw [hd]; rfl
    rw [hdv]
    simpa only [LinearMap.map_smul₂, smul_eq_mul] using h2
  have hzero : d = 0 := by
    have hnd := OrbitMeasuresProof.restrict_nondegenerate R.pairing hz
    exact hnd.2 d (fun u => by
      rw [LinearMap.BilinForm.restrict_apply]
      exact horth u)
  rw [hd, sub_eq_zero] at hzero
  exact congrArg Subtype.val hzero

end Langlands.Endoscopy.LieKernel
