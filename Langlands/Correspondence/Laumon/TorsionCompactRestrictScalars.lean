import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChange
import WeilConjectures.AlgebraicGeometry.EtaleRestrictScalarsFunctorComparisons
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Compactly supported cohomology and restriction of scalars

Let `Λ → L` be a homomorphism of fields with `Λ` finite, `f : Y ⟶ Spec k` a morphism with a
compactification, and `G` an étale sheaf of `L`-vector spaces on `Y`. Restricting the scalars of
`G` from `L` to `Λ` (`Sheaf.restrictScalars`) commutes with compactly supported cohomology
`H^i_c(Y_k̄, -)` (`torsionCompactCohomologyRestrictScalarsIso`). Hence the dimension over `Λ` of
`H^i_c` of the restricted sheaf is `[L : Λ]` times the dimension over `L` of `H^i_c(Y_k̄, G)`,
and the Euler characteristics satisfy `χ_c^Λ(G) = [L : Λ] · χ_c^L(G)`
(`torsionCompactEulerCharacteristic_restrictScalars`), with `[L : Λ] = Module.finrank Λ L`.

The isomorphism composes the coefficient-change comparisons of weil-conjectures: pullback to the
geometric fibre commutes with restriction of scalars (`Etale.upperStarRestrictScalarsIsoSheaf`),
and so do derived compactly supported global sections
(`Etale.compactlySupportedGlobalSectionsRestrictScalarsIso`) and cohomology of complexes
(`Functor.mapDerivedCategoryHomologyFunctorIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (Λ L : Type (u + 1)) [Field Λ] [Field L] [Finite Λ] [Finite L] [Algebra Λ L]
  {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [HasCompactification f]

/-- **Compactly supported cohomology commutes with restriction of scalars.** For a sheaf `G` of
`L`-vector spaces, `H^i_c` of `G` with scalars restricted to `Λ` is `H^i_c(Y_k̄, G)` with scalars
restricted to `Λ`. -/
def torsionCompactCohomologyRestrictScalarsIso
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} L)) (i : ℤ) :
    torsionCompactCohomology Λ f
        ((Sheaf.restrictScalars Y.smallEtaleTopology (algebraMap Λ L)).obj G) i ≅
      (ModuleCat.restrictScalars (algebraMap Λ L)).obj (torsionCompactCohomology L f G i) := by
  letI : HasDerivedCategory.{u + 1} (ModuleCat.{u + 1} Λ) :=
    HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _
  letI : HasDerivedCategory.{u + 1} (ModuleCat.{u + 1} L) :=
    HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _
  let ρ := algebraMap Λ L
  let p := f.geometricFiberProj
  let a := f.geometricFiberToAlgebraicClosure
  let G' := (Etale.upperStar (ModuleCat.{u + 1} L) p).obj G
  let K' := (DerivedCategory.singleFunctor (Sheaf _ (ModuleCat.{u + 1} L)) 0).obj G'
  let e₁ : (DerivedCategory.singleFunctor _ 0).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) p).obj
        ((Sheaf.restrictScalars Y.smallEtaleTopology ρ).obj G)) ≅
      (Sheaf.derivedRestrictScalars _ ρ).obj K' :=
    (DerivedCategory.singleFunctor _ 0).mapIso
        ((Etale.upperStarRestrictScalarsIsoSheaf ρ p).app G) ≪≫
      (((Sheaf.restrictScalars _ ρ).mapDerivedCategorySingleFunctor 0).app G').symm
  let X := (Etale.compactlySupportedGlobalSections (ModuleCat.{u + 1} L) a).obj K'
  let e₃ : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) i).obj
      ((ModuleCat.derivedRestrictScalars ρ).obj X) ≅
      (ModuleCat.restrictScalars ρ).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} L) i).obj X) :=
    ((Functor.mapDerivedCategoryHomologyFunctorIso (ModuleCat.restrictScalars.{u + 1} ρ) i).app
      X).symm
  exact (Etale.compactlySupportedCohomology (ModuleCat.{u + 1} Λ) a i).mapIso e₁ ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) i).mapIso
      ((Etale.compactlySupportedGlobalSectionsRestrictScalarsIso ρ a).app K') ≪≫ e₃

omit [Finite Λ] [Finite L] in
/-- Restricting the scalars of a vector space over `L` to `Λ` multiplies its dimension by
`[L : Λ]`. -/
theorem finrank_restrictScalars_obj (V : ModuleCat.{u + 1} L) :
    Module.finrank Λ ((ModuleCat.restrictScalars (algebraMap Λ L)).obj V) =
      Module.finrank Λ L * Module.finrank L V := by
  let : Module Λ V := Module.compHom V (algebraMap Λ L)
  have : IsScalarTower Λ L V := ⟨fun a b v ↦ by
    change (a • b) • v = algebraMap Λ L a • (b • v)
    rw [Algebra.smul_def, mul_smul]⟩
  rw [Module.finrank_mul_finrank]
  rfl

omit [Finite L] in
/-- The dimension of `H^i_c` of the restriction of scalars of a sheaf of `L`-vector spaces is
`[L : Λ]` times the dimension of its `H^i_c` over `L`. -/
theorem finrank_torsionCompactCohomology_restrictScalars
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} L)) (i : ℤ) :
    Module.finrank Λ (torsionCompactCohomology Λ f
        ((Sheaf.restrictScalars Y.smallEtaleTopology (algebraMap Λ L)).obj G) i) =
      Module.finrank Λ L * Module.finrank L (torsionCompactCohomology L f G i) := by
  rw [(torsionCompactCohomologyRestrictScalarsIso Λ L f G i).toLinearEquiv.finrank_eq,
    finrank_restrictScalars_obj]

omit [Finite L] in
/-- **`χ_c` and restriction of scalars.** For a finite extension `L` of a finite field `Λ` and a
sheaf `G` of `L`-vector spaces, `χ_c` of `G` viewed as a sheaf of `Λ`-vector spaces is
`[L : Λ] · χ_c(G)`. -/
theorem torsionCompactEulerCharacteristic_restrictScalars
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} L)) :
    torsionCompactEulerCharacteristic Λ f
        ((Sheaf.restrictScalars Y.smallEtaleTopology (algebraMap Λ L)).obj G) =
      Module.finrank Λ L * torsionCompactEulerCharacteristic L f G := by
  unfold torsionCompactEulerCharacteristic
  simp_rw [finrank_torsionCompactCohomology_restrictScalars, Nat.cast_mul]
  rw [mul_finsum]
  congr 1
  funext i
  ring

end Langlands.Henniart.Laumon
