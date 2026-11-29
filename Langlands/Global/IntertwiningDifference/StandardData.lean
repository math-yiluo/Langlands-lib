import Langlands.GroupScheme.Rational.ParabolicRootRadicals
import Langlands.GroupScheme.Rational.StandardRepresentability
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.LeviSubgroup

/-! # Parabolics represented by standard subgroup functors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {G P M U : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

omit [IsAffineHom G.X.hom] in
/-- A homomorphism of group schemes that is a closed immersion represents its own image subgroup
functor. -/
theorem isRepresentedBy_range_of_isClosedImmersion (p : P ⟶ G)
    [IsClosedImmersion p.hom.hom.left] : (SubgroupFunctor.range p).IsRepresentedBy p :=
  ⟨Over.mono_of_mono_left _, rfl⟩

/-- Let `G` be connected reductive with maximal split torus `i`, generic cocharacter `ν` and a set
`J` of simple relative roots. Let `p : P → G` be a closed immersion with image
`standardParabolic i ν J`, `l : M → P` a rational Levi subgroup with the image of `l ≫ p` equal to
`standardLevi i ν J`, and `iU : U → P` a geometric unipotent radical. Then the image of `iU ≫ p`
is `standardUnipotent i ν J`. -/
theorem range_radical_eq_standardUnipotent (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
    (hp : SubgroupFunctor.range p = standardParabolic i ν J)
    {l : M ⟶ P} (hl : IsRationalLeviSubgroup l)
    (hlp : SubgroupFunctor.range (l ≫ p) = standardLevi i ν J)
    {iU : U ⟶ P} (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) :
    SubgroupFunctor.range (iU ≫ p) = standardUnipotent i ν J := by
  let : Smooth G.X.hom := hG.smooth
  let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  obtain ⟨⟨ζ, hζ⟩, hall⟩ := standardCocharacter k G hG T i hi ν hν J hJ
  obtain ⟨hPζ, hLζ, hUζ⟩ := hall ζ hζ
  have hmonoP : Mono p.hom.hom := Over.mono_of_mono_left _
  have hlc : IsClosedImmersion l.hom.hom.left := hl.isClosedSubgroup
  have hmonoL : Mono (l ≫ p).hom.hom := by
    have : Mono l.hom.hom := Over.mono_of_mono_left _
    rw [Grp.comp_hom_hom]
    exact mono_comp _ _
  have hP : (Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy p :=
    ⟨hmonoP, hp.trans hPζ⟩
  have hZ : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy (l ≫ p) :=
    ⟨hmonoL, hlp.trans hLζ⟩
  rw [Dynamic.range_comp_radical_eq_unipotent_of_reductive_centralizer
    (CommGroupScheme.groupHom ζ ≫ i) hP hZ hl.isConnectedReductive hU, hUζ]

end Langlands.GroupScheme
