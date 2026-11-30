import Langlands.Geometry.Building.SU3Regression.RootsAndBuilding

/-!
# The quasi-split `SU_3`: graded indices of the affine root groups

For the quasi-split `SU_3` of a separable quadratic extension `E/F` of a nonarchimedean local
field (the Library's `HermitianRoot.SchemeModel.groupScheme F E H w hw` with middle index
`Unit`) and every valuation building datum `B` of it, `SU3RootGradedIndexStatement` gives the
index `[U_ψ : U_{ψ+}]` of the affine root groups of `B` (KP Definition 6.3.1) in terms of the
affine roots of `B` (KP Definition 6.3.4) and `q = #𝓀[F]` (KP §3.2, Lemma 3.2.5).

This is a statement; nothing here proves it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open scoped Classical in
/-- **Graded indices of the affine root groups of `SU_3`** (KP §3.2, Lemma 3.2.5). Let `B` be
valuation building data of `G = HermitianRoot.SchemeModel.groupScheme F E H w hw`, `b` a
relative root and `ψ` an affine function on the apartment with derivative `b`. Then
`[U_ψ : U_{ψ+}] = q ^ (e₁ + e₂)` with `q = #𝓀[F]`, where

* `e₁ = 0` unless `ψ` is an affine root; for an affine root, `e₁ = 2` if `2b` is a relative
  root and `E/F` is unramified, and `e₁ = 1` otherwise;
* `e₂ = 1` if `2b` is a relative root and `2ψ` is an affine root, and `e₂ = 0` otherwise.

The index is `Subgroup.relIndex`, which is `0` for an infinite index, so the equation also
asserts that the index is finite. -/
def SU3RootGradedIndexStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (E : Type u) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra.IsSeparable F E]
    (H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit) (w : Unit → Eˣ)
    (hw : ∀ i, (w i : E) = H.weight i)
    (B : ValuationBuildingData (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (b : relativeRoots B.i) (ψ : B.Apartment →ᵃ[ℝ] ℝ),
    ψ.linear = rootForm B.i b →
      (B.apartment.affineRootGroupPlus b ψ).relIndex (B.affineRootGroup b ψ) =
        Nat.card 𝓀[F] ^
          ((if ψ ∈ B.affineRoots then
              (if 2 • (b : characterLattice B.S) ∈ relativeRoots B.i ∧
                  IsUnramifiedLocalQuadratic F E then 2 else 1)
            else 0) +
           (if 2 • (b : characterLattice B.S) ∈ relativeRoots B.i ∧
               (2 : ℝ) • ψ ∈ B.affineRoots then 1 else 0))

end Langlands.Geometry.Building
