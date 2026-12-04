import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionBoundStatement

/-! # The multicross equality criterion on the geometric fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- In a geometrically reduced and geometrically connected proper curve, a sharp lower
bound for Picard torsion implies that the algebraic-closure base change has only
multicross singularities. The arithmetic and geometric genera and the torsion are
computed on the reduction of the original curve. -/
def CurvePicardGeometricEqualityStatement : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) (p : Y ⟶ Spec (.of k)) [IsProper p]
    (ℓ : ℕ) [Fact ℓ.Prime],
    topologicalKrullDim Y = 1 → GeometricallyReduced p → GeometricallyConnected p →
    (ℓ : k) ≠ 0 →
      let Z := Y.nilradical.subscheme
      let r := Y.nilradical.subschemeι ≫ p
      letI : IsProper r := inferInstanceAs (IsProper (Y.nilradical.subschemeι ≫ p))
      letI : Z.Over (Spec (.of k)) := ⟨r⟩
      let V := AddSubgroup.torsionBy (Additive Z.Pic) (ℓ : ℤ)
      letI : Module (ZMod ℓ) V := AddSubgroup.torsionBy.zmodModule
      Scheme.arithmeticGenus k Z + curveGeometricGenus r ≤ Module.finrank (ZMod ℓ) V →
        let b := Spec.algebraMap k (AlgebraicClosure k)
        let q := pullback.snd p b
        ∀ y : (pullback p b : Scheme),
          (q.stalkMap y).hom.FormallySmooth ∨ IsMulticrossPoint q y

end Langlands.AbelianScheme
