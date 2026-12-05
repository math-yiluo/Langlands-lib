import Langlands.Automorphic.GeneralLinearCuspidalDatumPacket
import Langlands.Global.GeneralLinearStandardParabolicFamily
import Langlands.Global.AdelicLeadingCuspidalComponents

/-! # Sections of a cuspidal datum of `GL_n` are cuspidal along their parabolic

The statement that a section of a cuspidal datum of `GL_n`, read on the points of the group
scheme `GL_n`, has vanishing constant terms along every standard parabolic properly contained in
the standard parabolic of the datum's block shape, in the standard parabolic family
`GeneralLinearStandardFamily.family F n`. This file states the proposition and does not prove
it. See the paired Markdown. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme

private local instance datumCuspidalIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance datumCuspidalLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- **Cuspidality of cuspidal-datum sections along their parabolic.** Let `F` be a number
field, `d : Fin k → ℕ` with `∑ j, (d j + 1) = n`, and `S j` cuspidal automorphic realizations of
`GL_{d j + 1}`. Every section `φ` of the datum (`IsCuspidalDatumSection`), read on the points of
the group scheme `GL_n` through `adelicHomeomorph F n`, has zero constant term
`∫_{U_Q(F) \ U_Q(𝔸)} φ(u g) du` along every standard parabolic `Q` of the standard family
`GeneralLinearStandardFamily.family F n` that is strictly smaller than the standard parabolic of
the block shape `cuspidalDatumShape d hd`. -/
def GeneralLinearCuspidalDatumSectionCuspidalStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
    (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n) (S : ∀ j, CuspidalOperatorRealization F (d j))
    (φ : AdelicGL F n → ℂ), IsCuspidalDatumSection d hd S φ →
      (GeneralLinearStandardFamily.family F n).IsCuspidalAlong
        (GeneralLinearStandardFamily.blockIndex F n (cuspidalDatumShape d hd))
        (φ ∘ GeneralLinearGroupPoints.adelicHomeomorph F n)

end Langlands.Automorphic.DiscreteHeckeIsolation
