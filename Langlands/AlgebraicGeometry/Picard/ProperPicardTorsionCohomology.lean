import WeilConjectures.AlgebraicGeometry.Curve.Kummer
import WeilConjectures.AlgebraicGeometry.Picard.Group
import WeilConjectures.AlgebraicGeometry.ReductionUniversalHomeomorphism
import WeilConjectures.AlgebraicGeometry.Sites.GmPicard
import WeilConjectures.AlgebraicGeometry.Sites.RootsOfUnity
import WeilConjectures.Mathlib.Algebra.Module.Torsion.Basic
import WeilConjectures.Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.TopologicalInvariance

/-! # Étale cohomology and prime-to-characteristic Picard torsion -/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace Langlands.AlgebraicGeometry.Picard

/-- The torsion in the Picard group of a proper scheme over an algebraically closed
field is the first étale cohomology of the corresponding constant cyclic sheaf. -/
theorem nonempty_picardTorsion_addEquiv_constantZModH1
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsProper p] (n : ℕ) (hn : (n : k) ≠ 0) :
    Nonempty (AddSubgroup.torsionBy (Additive X.Pic) (n : ℤ) ≃+
      Sheaf.H (X.constantZMod n) 1) := by
  have : NeZero (n : k) := ⟨hn⟩
  have : NeZero n := .of_neZero_natCast k
  obtain ⟨-, -, ζ, hζ, -⟩ := IsSepClosed.exists_isPrimitiveRoot.{u, u} k n
  obtain ⟨e⟩ := nonempty_addEquiv_sheafH_rootsOfUnitySheaf_one_of_isProper p n hn
  let rootIso := (Sheaf.functorH X.smallEtaleTopology 1).mapIso
    (X.constantZModIsoRootsOfUnitySheaf n p hζ)
  exact ⟨(AddSubgroup.torsionByCongr (Scheme.Pic.toCohomologicalPicardGroupAddEquiv X) n).trans
    (e.symm.trans rootIso.addCommGroupIsoToAddEquiv.symm)⟩

/-- Constant cyclic étale cohomology is invariant under universal homeomorphisms. -/
def constantZModCohomologyAddEquiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsUniversalHomeomorphism f] (n q : ℕ) :
    Sheaf.H (Y.constantZMod n) q ≃+ Sheaf.H (X.constantZMod n) q :=
  let e := (Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} f).app
    (AddCommGrpCat.of (ULift.{u + 1} (ZMod n)))
  (Etale.cohomologyEquiv f (Y.constantZMod n) q).trans
    (((Sheaf.functorH X.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv)

/-- Reduction preserves the additive group of invertible-order Picard torsion of a
proper scheme over an algebraically closed field. -/
theorem nonempty_picardTorsion_addEquiv_reduction
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsProper p] (n : ℕ) (hn : (n : k) ≠ 0) :
    Nonempty (AddSubgroup.torsionBy (Additive X.Pic) (n : ℤ) ≃+
      AddSubgroup.torsionBy (Additive X.nilradical.subscheme.Pic) (n : ℤ)) := by
  let i := X.nilradical.subschemeι
  have : Surjective i :=
    (reduction_isReduced_isClosedImmersion_isSurjective_isUniversalHomeomorphism X).2.2.1
  obtain ⟨e⟩ := nonempty_picardTorsion_addEquiv_constantZModH1 p n hn
  obtain ⟨e'⟩ := nonempty_picardTorsion_addEquiv_constantZModH1 (i ≫ p) n hn
  exact ⟨e.trans ((constantZModCohomologyAddEquiv i n 1).trans e'.symm)⟩

end Langlands.AlgebraicGeometry.Picard
