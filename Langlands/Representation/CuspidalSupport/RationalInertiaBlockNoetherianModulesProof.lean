import Langlands.Representation.CuspidalSupport.RationalInertiaBlockNoetherianModulesStatement
import Langlands.Representation.CuspidalSupport.RationalSummandHomEquivalenceProof
import Langlands.Representation.CuspidalSupport.RationalSummandEndNoetherianProof
import Langlands.Representation.CuspidalSupport.RestrictionConstituentExistence
import Langlands.Representation.CuspidalSupport.RationalNormKernelFiniteRestrictionProof

/-! # Renard VI.4.4, end of the proof of the Corollary

The inertia block `M(G)[π]` of an irreducible cuspidal representation `π` is
equivalent to the category of right modules over a left and right noetherian
`ℂ`-algebra, namely the endomorphism ring of the compact induction `Π` of an
irreducible summand of the restriction of `π` to the common norm kernel. The
proof combines the VI.4.1 Theorem `rationalSummandHomEquivalence` with the
VI.4.4 Corollary `rationalSummandEndNoetherian`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe uF uV

open Aubert.General Aubert.General.RationalPointFamily GroupScheme

/-- **Renard VI.4.4, end of the proof of the Corollary.** For an irreducible
cuspidal `π`, the inertia block `M(G)[π]` is equivalent to the category of right
modules over the left and right noetherian `ℂ`-algebra `End Π`, where `Π` is the
compact induction from the common norm kernel of an irreducible subrepresentation
of the restriction of `π`. -/
theorem rationalInertiaBlockNoetherianModules :
    RationalInertiaBlockNoetherianModulesStatement.{uF, uV} := by
  intro F _ _ _ _ G hG T i hi _ _ _ ν hν hStandard hRoots hU h π hπ hcusp
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  let : TopologicalSpace (GroupScheme.rationalPoints G) := rationalPointTopology F G.X
  -- An irreducible summand `ρ` of the restriction of `π` (VI.3.2(ii)).
  obtain ⟨W, hW⟩ :=
    rationalNormKernelConstituent_of_finiteRestriction rationalNormKernelFiniteRestriction
      F G hG π hπ
  let H := rationalCommonNormKernel G
  let ρ := SmoothRep.subrepresentation (SmoothRep.restrictSubgroup H π) W
  have hρ : ρ.IsIrreducible := hW
  let j : ρ ⟶ SmoothRep.restrictSubgroup H π :=
    SmoothRep.subtype (SmoothRep.restrictSubgroup H π) W
  have hj : Function.Injective (SmoothRep.hom j) :=
    SmoothRep.subtype_injective (SmoothRep.restrictSubgroup H π) W
  -- VI.4.1 Theorem: `Π` lies in the block and `Hom(Π, •)` is an equivalence.
  obtain ⟨hmem, hEq⟩ :=
    rationalSummandHomEquivalence F G hG T i hi ν hν hStandard hRoots hU π hπ hcusp ρ hρ j hj
  -- VI.4.4 Corollary: `End Π` in the smooth category is left and right noetherian.
  have hEnd :=
    rationalSummandEndNoetherian F G hG T i hi ν hν hStandard hRoots hU π hπ hcusp ρ hρ j hj
  let Q := rationalInertiaBlockProperty G (rationalInertiaBaseLift G π)
  let P : Q.FullSubcategory := ⟨_, hmem⟩
  -- The endomorphism rings of `P` in the block and of `Π` in the smooth category agree.
  let e : End P ≃+* End P.obj :=
    { Q.fullyFaithfulι.mulEquivEnd P with map_add' := fun _ _ => rfl }
  have : (preadditiveCoyonedaObj P).IsEquivalence := hEq
  have : IsNoetherianRing (End P.obj) := hEnd.1
  have : IsNoetherianRing (End P.obj)ᵐᵒᵖ := hEnd.2
  exact ⟨End P, inferInstance, inferInstance,
    isNoetherianRing_of_ringEquiv _ e.symm,
    isNoetherianRing_of_ringEquiv _ e.op.symm,
    ⟨(preadditiveCoyonedaObj P).asEquivalence⟩⟩

end Langlands.CuspidalSupport
