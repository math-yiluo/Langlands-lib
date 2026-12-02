import Langlands.Geometry.EtaleCohomologicalDimensionStatement
import Langlands.Cohomology.EtaleFiniteness.ModuleAbelianProof
import WeilConjectures.AlgebraicGeometry.Sites.CohomologicalDimension
import WeilConjectures.AlgebraicGeometry.Sites.TorsionSheaf

/-! # Proof of the bound `cd(X) ≤ 2 dim X` over a separably closed field

Proves `TorsionCohomologicalDimensionStatement` (SGA 4, Exp. X, Cor. 4.3; Milne, *Étale
cohomology*, VI, Thm. 1.1) for the Library's module-valued small-étale cohomology. The bound
for torsion abelian sheaves valued in `AddCommGrpCat.{u + 1}` is
`AlgebraicGeometry.Scheme.subsingleton_H_of_two_mul_lt_of_isSepClosed`; the comparison
`Langlands.Cohomology.etaleModuleAbelianCohomology` transfers it to module coefficients.
See `EtaleCohomologicalDimensionProof.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Geometry.EtaleDerivedSections

/-- **Cohomological dimension of a variety over a separably closed field.** For a scheme `X`
of finite type over a separably closed field with `dim X ≤ d` and a sheaf of `R`-modules `F`
on `X_ét` killed by a nonzero integer, `H^q(X_ét, F) = 0` for every `q > 2d`. -/
theorem torsionCohomologicalDimension : TorsionCohomologicalDimensionStatement.{u} := by
  intro K _ _ X a _ _ d hX R _ F N hN hF q hq
  -- A scheme of finite type over a field is Noetherian, hence quasi-compact and
  -- quasi-separated.
  have := LocallyOfFiniteType.isLocallyNoetherian a
  have := QuasiCompact.compactSpace_of_compactSpace a
  -- The underlying abelian sheaf of `F`, lifted to `AddCommGrpCat.{u + 1}`.
  let G := (Langlands.Cohomology.EtaleModuleAbelian.liftSheaf X R).obj F
  have hG : N • 𝟙 G = 0 := by
    simpa only [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_zero] using
      congrArg (Langlands.Cohomology.EtaleModuleAbelian.liftSheaf X R).map hF
  have hGt : G.IsTorsion := Scheme.isTorsion_of_nsmul_id_eq_zero (Nat.pos_of_ne_zero hN) hG
  have := Scheme.subsingleton_H_of_two_mul_lt_of_isSepClosed d a hX G hGt q hq
  obtain ⟨e⟩ := Langlands.Cohomology.etaleModuleAbelianCohomology X R F G ⟨Iso.refl _⟩ q
  exact e.toEquiv.subsingleton

end Langlands.Geometry.EtaleDerivedSections
