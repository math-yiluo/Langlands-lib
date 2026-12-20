import Langlands.Ngo.Endoscopy.Monodromy

/-! # A connected cover for the image of outer monodromy -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

universe u v

namespace Langlands.Ngo.EtaleRightTorsor

/-- A finite discrete torsor has a finite étale scheme of frames. At a geometric
point, reduction to the image of monodromy gives a connected such scheme with
a lift of the point and a unique pointed comparison to the original torsor. -/
def FiniteFrameCoverStatement : Prop :=
  ∀ {X : Scheme.{u}} (D : Type v) [Group D],
    (∀ [Finite D] (τ : EtaleRightTorsor X D),
      ∃ (P : Over X) (s : τ.F.obj (op P)),
        IsFinite P.hom ∧ Etale P.hom ∧ Surjective P.hom ∧
        ∀ V : Over X, Function.Bijective fun t : V ⟶ P => τ.F.map t.op s) ∧
    (∀ [ConnectedSpace X] [IsLocallyNoetherian X]
      {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
      (τ : EtaleRightTorsor X D) (p : τ.Frame x) (ρ : endoscopicPiOne x →* D),
      τ.HasMonodromy x p ρ →
      Finite ρ.range ∧
      ∃ (σ : EtaleRightTorsor X ρ.range) (q : σ.Frame x),
        σ.HasMonodromy x q ρ.rangeRestrict ∧
        (∃! a : ChangeOfGroup σ τ ρ.range.subtype, a.map.app (op (Over.mk x)) q = p) ∧
        ∃ (P : Over X) (s : σ.F.obj (op P)) (y : Over.mk x ⟶ P),
          IsFinite P.hom ∧ Etale P.hom ∧ Surjective P.hom ∧ ConnectedSpace P.left ∧
          (∀ V : Over X, Function.Bijective fun t : V ⟶ P => σ.F.map t.op s) ∧
          σ.F.map y.op s = q)

end Langlands.Ngo.EtaleRightTorsor
