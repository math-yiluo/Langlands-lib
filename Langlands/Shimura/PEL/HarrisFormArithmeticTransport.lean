import Langlands.Shimura.PEL.RegularFormClassTransport
import Langlands.Shimura.PEL.HarrisFormArithmeticStatement

/-! # Transport of the arithmetic of Harris forms -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL

open Global

section Center

variable {E F E' F' : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Field E'] [NumberField E'] [IsTotallyReal E']
  [Field F'] [NumberField F'] [IsTotallyComplex F']
  [Algebra E' F'] [IsQuadraticExtension E' F'] [IsScalarTower ℚ E' F']

omit [NumberField E] [IsScalarTower ℚ E F] [NumberField E']
    [IsScalarTower ℚ E' F'] in
/-- Complex conjugation commutes with an isomorphism of CM fields.
Apply a complex embedding on the target and use injectivity. -/
theorem cmConjugation_comm_of_ringEquiv (f : F ≃+* F') (x : F) :
    f (cmConjugation E F x) = cmConjugation E' F' (f x) := by
  let φ : F' →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  exact (embedding_cmConjugation E F (φ.comp f.toRingHom) x).trans
    (embedding_cmConjugation E' F' φ (f x)).symm

local notation "Af" => FiniteAdeles ℚ

private theorem finiteCenterConjugation_comm (f : F ≃+* F') (z : Af ⊗[ℚ] F) :
    let m := Algebra.TensorProduct.congr (AlgEquiv.refl : Af ≃ₐ[Af] Af) f.toRatAlgEquiv
    m (harrisFiniteCenterConjugation (E := E) z) =
      harrisFiniteCenterConjugation (E := E') (m z) := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    change a ⊗ₜ[ℚ] f (cmConjugation E F x) = a ⊗ₜ[ℚ] cmConjugation E' F' (f x)
    rw [cmConjugation_comm_of_ringEquiv (E := E) (E' := E')]
  | add z w hz hw => simp only [map_add, hz, hw]

variable (e : E ≃+* E') (f : F ≃+* F')
  (he : ∀ a, f (algebraMap E F a) = algebraMap E' F' (e a))

private def mapCenter (a : HarrisLocallyStandardCenter (E := E) (F := F)) :
    HarrisLocallyStandardCenter (E := E') (F := F') := by
  refine ⟨Units.map e.toMonoidHom a.val, ?_, ?_⟩
  · intro φ
    exact a.property.1 (φ.comp e.toRingHom)
  · obtain ⟨c, z, hz⟩ := a.property.2
    let m := Algebra.TensorProduct.congr (AlgEquiv.refl : Af ≃ₐ[Af] Af) f.toRatAlgEquiv
    refine ⟨c, Units.map m.toMonoidHom z, ?_⟩
    have h := congrArg m hz
    rw [map_mul, map_mul, m.commutes, finiteCenterConjugation_comm (E' := E') f] at h
    change (1 : Af) ⊗ₜ[ℚ] f (algebraMap E F (a.val : E)) = _ at h
    rwa [he] at h

/-- Isomorphisms of the CM tower transport the positive central units
and their rational-multiplier and finite-adelic norm factorizations. -/
def harrisLocallyStandardCenterEquiv :
    HarrisLocallyStandardCenter (E := E) (F := F) ≃
      HarrisLocallyStandardCenter (E := E') (F := F') where
  toFun := mapCenter e f he
  invFun := mapCenter e.symm f.symm fun a => by
    apply f.injective
    rw [f.apply_symm_apply, he, e.apply_symm_apply]
  left_inv a := Subtype.ext (Units.ext (e.symm_apply_apply (a.val : E)))
  right_inv a := Subtype.ext (Units.ext (e.apply_symm_apply (a.val : E')))

end Center

open LocallyStandardRegularForm

variable {E F A E' F' A' : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Field E'] [NumberField E'] [IsTotallyReal E']
  [Field F'] [NumberField F'] [IsTotallyComplex F']
  [Algebra E' F'] [IsQuadraticExtension E' F'] [IsScalarTower ℚ E' F']
  [Ring A'] [Algebra E' A'] [Algebra F' A']
  [Algebra ℚ A'] [IsScalarTower ℚ E' A']
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) (D' : CentralSimpleUnitaryData E' F' A' n)

/-- The Harris form arithmetic transfers across isomorphic CM fields and
intertwining rational algebra equivalences. -/
theorem harrisFormArithmetic_of_equiv (e : E ≃+* E') (f : F ≃+* F') (g : A ≃ₐ[ℚ] A')
    (hef : ∀ a, f (algebraMap E F a) = algebraMap E' F' (e a))
    (heg : ∀ a, g (algebraMap E A a) = algebraMap E' A' (e a))
    (hg : ∀ a, g (D.rationalInvolution a) = D'.rationalInvolution (g a))
    [IsScalarTower E F A] [IsScalarTower E' F' A']
    (h : HarrisFormArithmeticStatement D) : HarrisFormArithmeticStatement D' := by
  let classes := classesEquiv g hg
  let center := harrisLocallyStandardCenterEquiv e f hef
  have hcenter (a : HarrisLocallyStandardCenter (E := E') (F := F')) :
      e ((center.symm a).val : E) = (a.val : E') :=
    congrArg (fun b : HarrisLocallyStandardCenter (E := E') (F := F') => (b.val : E'))
      (center.apply_symm_apply a)
  have hnorm (z : F) : e (Algebra.norm E z) = Algebra.norm E' (f z) := by
    rw [Algebra.norm_eq_of_equiv_equiv e f (RingHom.ext fun a => (hef a).symm),
      e.apply_symm_apply]
  have hrat (q : ℚ) : e (algebraMap ℚ E q) = algebraMap ℚ E' q :=
    e.toRatAlgEquiv.commutes q
  obtain ⟨hfinite, heven, hodd⟩ := h
  refine ⟨Finite.of_injective classes.symm classes.symm.injective, ?_, ?_⟩
  · intro hn
    let := heven hn
    exact ⟨fun a b => classes.symm.injective (Subsingleton.elim _ _)⟩
  · intro hn
    obtain ⟨make, hmake, hsurj, heq⟩ := hodd hn
    let make' (a : HarrisLocallyStandardCenter (E := E') (F := F')) :=
      LocallyStandardRegularForm.map g hg (make (center.symm a))
    have hclass (a : HarrisLocallyStandardCenter (E := E') (F := F')) :
        classOf D'.rationalInvolution (make' a) =
          classes (classOf D.rationalInvolution (make (center.symm a))) := rfl
    refine ⟨make', ?_, ?_, ?_⟩
    · intro a
      change g ((make (center.symm a)).unit : A) = algebraMap E' A' (a.val : E')
      rw [hmake, heg, hcenter]
    · intro q
      obtain ⟨a, ha⟩ := hsurj (classes.symm q)
      refine ⟨center a, ?_⟩
      change classOf D'.rationalInvolution (make' (center a)) = q
      change classOf D.rationalInvolution (make a) = classes.symm q at ha
      rw [hclass, center.symm_apply_apply, ha, classes.apply_symm_apply]
    · intro a b
      rw [hclass, hclass, classes.injective.eq_iff, heq]
      constructor
      · rintro ⟨c, z, hc, hz⟩
        refine ⟨c, Units.map f.toMonoidHom z, hc, ?_⟩
        change (a.val : E') = (b.val : E') * algebraMap ℚ E' (c : ℚ) *
          Algebra.norm E' (f (z : F))
        simpa only [map_mul, hcenter, hnorm, hrat] using congrArg e hz
      · rintro ⟨c, z, hc, hz⟩
        refine ⟨c, Units.map f.symm.toMonoidHom z, hc, e.injective ?_⟩
        change e ((center.symm a).val : E) = e (((center.symm b).val : E) *
          algebraMap ℚ E (c : ℚ) * Algebra.norm E (f.symm (z : F')))
        rwa [map_mul, map_mul, hcenter, hcenter, hnorm, f.apply_symm_apply, hrat]

end Langlands.Shimura.PEL
