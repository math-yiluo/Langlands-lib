import Langlands.Stabilization.Geometric.HeckeGeometricCriteria

/-! # Change of auxiliary choices in the geometric recursion -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

namespace GeometricSetting

/-- A comparison on tests and semisimple parts, with normalization of
each extended basis vector allowed to vary. -/
structure Transport (A B : GeometricSetting F) where
  places : A.V = B.V
  quasi : A.G.toMultipleGroup.IsQuasiSplit ↔ B.G.toMultipleGroup.IsQuasiSplit
  test : A.T.space →ₗ[ℂ] B.T.space
  part : A.ζ.Part A.V ≃ B.ζ.Part B.V
  finite : ∀ P, B.T.LocallyFinite P → A.T.LocallyFinite (part ⁻¹' P)
  pull : ∀ p, B.D.U (part p) →ₗ[ℂ] A.D.U p
  eval : ∀ p d f, (pull p d).val f = d.val (test f)
  index : ∀ p, A.D.delta p ≃ B.D.delta (part p)
  scale : A.D.ΔE → ℂˣ
  basis : ∀ p d, pull p (B.D.B (part p) (index p d)) =
    (scale ⟨p,d⟩ : ℂ) • A.D.B p d
  stable : ∀ d : A.D.ΔE, d ∈ A.D.Δ ↔ Equiv.sigmaCongr part index d ∈ B.D.Δ
  admissible : ∀ d : A.D.ΔE, A.D.admissibleΔE d ↔
    B.D.admissibleΔE (Equiv.sigmaCongr part index d)

namespace Transport

variable {A B : GeometricSetting F}

/-- Keep the original group, tests and bases fixed. -/
def fixed (A : GeometricSetting F) : Transport A A where
  places := rfl
  quasi := Iff.rfl
  test := LinearMap.id
  part := Equiv.refl _
  finite _ h := h
  pull _ := LinearMap.id
  eval _ _ _ := rfl
  index _ := Equiv.refl _
  scale _ := 1
  basis _ _ := (one_smul ℂ _).symm
  stable _ := Iff.rfl
  admissible _ := Iff.rfl

/-- Comparison before and after subtracting the proper terms, and of
the distribution with the distinguished term included when appropriate. -/
def Agrees (X : Transport A B) (C : CoefficientFamilies.{u,v,w,r} A.D)
    (E : CoefficientFamilies.{u,v,w,r} B.D) : Prop :=
  ∀ k p, C.properSum k p = X.pull p (E.properSum k (X.part p)) ∧
    (∀ d, C.residualCoordinates k p d =
      (X.scale ⟨p,d⟩ : ℂ) * E.residualCoordinates k (X.part p) (X.index p d)) ∧
    (A.D.A p).repr.symm (C.endoscopicCoordinates k p) =
      X.pull p ((B.D.A (X.part p)).repr.symm (E.endoscopicCoordinates k (X.part p)))

end Transport
end GeometricSetting

namespace CoefficientSystem

variable (S T : CoefficientSystem.{u,v,w,r} F)

/-- Relations between settings that carry along a specified transport. -/
abbrev Comparisons :=
  ∀ (i : ↥S.settings) (j : ↥T.settings), GeometricSetting.Transport i.val j.val → Prop

/-- Invariant input on each part, equal weights, and simultaneous matching
on related auxiliaries. The target match may differ by a stably null test. -/
def CompatibleChoices (R : S.Comparisons T) : Prop :=
  ∀ i j X, R i j X →
    (∀ k p, (i.val.D.A p).repr.symm (S.invariant i k p) =
      X.pull p ((j.val.D.A (X.part p)).repr.symm (T.invariant j k (X.part p)))) ∧
    ∃ e : (S.transfers i).reps.Index ≃ (T.transfers j).reps.Index, ∀ a,
      ((S.transfers i).aux a).weight = ((T.transfers j).aux (e a)).weight ∧
      ∃ Y, R (S.next i a) (T.next j (e a)) Y ∧
        ∀ f, ∃ g h, ((S.transfers i).aux a).Match f g ∧
          ((T.transfers j).aux (e a)).Match (X.test f) h ∧
          h - (show ((T.transfers j).aux (e a)).tests.space from Y.test g) ∈
            ((T.transfers j).aux (e a)).basis.stablyNull

end CoefficientSystem

/-- Transport of the solution of (7.1)–(7.4) and independence at a
common source with its bases fixed. -/
def CoefficientTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (S T : CoefficientSystem.{u,v,w,r} F),
    S.Inputs → T.Inputs → (∀ i : ↥S.settings, i.val.D.NormalizedTests) →
    (∀ i, (S.transfers i).Matches) → (∀ j, (T.transfers j).Matches) →
    ∀ (R : S.Comparisons T), S.CompatibleChoices T R →
    ∀ b c, S.IsSolution b → T.IsSolution c →
      (∀ i j X, R i j X →
        X.Agrees (S.families i (b i)) (T.families j (c j))) ∧
      ∀ (A : GeometricSetting F) (h : A ∈ S.settings) (l : A ∈ T.settings),
        R ⟨A,h⟩ ⟨A,l⟩ (.fixed A) →
        ∀ k p, let C := S.families ⟨A,h⟩ (b ⟨A,h⟩)
               let E := T.families ⟨A,l⟩ (c ⟨A,l⟩)
               C.endoscopicCoordinates k p = E.endoscopicCoordinates k p ∧
               C.residualCoordinates k p = E.residualCoordinates k p

end Langlands.Stabilization.Geometric
