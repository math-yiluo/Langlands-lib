import Langlands.Endoscopy.TwistedTransferFactor.FixedCocycle

/-! # Lifting cocycles and boundary witnesses to the fixed torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme LocalDuality TwistedConjugacy FixedTorus

universe u

private theorem natural {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (i : S ⟶ T)
    (σ : K ≃ₐ[F] K) (t : Points K S) : onPoints K i (σ • t) = σ • onPoints K i t := by
  change (_ ≫ t) ≫ (CommGroupScheme.groupHom i).hom.hom =
    _ ≫ t ≫ (CommGroupScheme.groupHom i).hom.hom
  rw [Category.assoc]

theorem fixedCocycle : FixedCocycleStatement.{u} := by
  intro F K _ _ _ S T θ i m z hz
  constructor
  · constructor
    · intro h
      choose f hf using fun σ => (m.range _).mp (h σ)
      have hmul (σ τ) : f (σ * τ) = f σ * σ • f τ := by
        apply m.injective
        rw [map_mul, natural, hf, hf, hf, z.property]
      refine ⟨⟨f, hmul⟩, hf, fun w hw => Subtype.ext (funext fun σ => m.injective ?_)⟩
      exact (hw σ).trans (hf σ).symm
    · rintro ⟨w, hw, _⟩ σ
      exact (m.range _).mpr ⟨w.val σ, hw σ⟩
  intro w hw
  have he : w.val = Function.invFun (onPoints K i) ∘ z.val := by
    funext σ
    rw [Function.comp_apply, ← hw σ, Function.leftInverse_invFun m.injective]
  refine ⟨he.symm ▸ hz.comp _, ?_, ?_⟩
  · apply Subtype.ext
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (funext hw)
  intro z' w' hw' _
  constructor
  · intro heq
    have hq : (Quotient.mk _ w : H1 (K ≃ₐ[F] K) (Points K S)) = Quotient.mk _ w' :=
      congrArg Subtype.val heq
    obtain ⟨s, hs⟩ := Quotient.exact hq
    refine ⟨onPoints K i s, (m.range _).mpr ⟨s, rfl⟩, fun σ => ?_⟩
    rw [← hw' σ, hs σ, map_mul, map_mul, map_inv, natural, hw σ]
  · rintro ⟨t, ht, heq⟩
    obtain ⟨s, rfl⟩ := (m.range _).mp ht
    apply Subtype.ext
    refine Quotient.sound ⟨s, fun σ => m.injective ?_⟩
    rw [map_mul, map_mul, map_inv, natural, hw' σ, hw σ, heq σ]

end Langlands.Endoscopy.TwistedTransferFactor
