import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingStatement
import Langlands.Global.StandardChamberWeylRealization
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.LocalWavePacketTargetConjugation
import Langlands.GroupScheme.Rational.RelativeSplitCentralDirectionsProof

/-! # Central components of the exponents of the main term

For the main term of Lapid's first limit argument (2011, §7, p.324) the exponent of the summand
indexed by `(Q, w, w')` is `Λ = wλ + w'λ̄'`. This module shows that `Λ` vanishes on the central
directions `𝔞_G` when `λ = i μ` and `λ' = i μ'` are imaginary with `μ`, `μ'` having equal
components in `𝔞_G^*`. Lapid takes `(λ, λ') ∈ i(𝔞_P^G)^* × i(𝔞_{P'}^G)^*` (Proposition 1,
p.313), where both central components are zero; equal, possibly nonzero, central components are
the Library's extension.

* `pair_restrictToTorus_realWeylParameter_central`: a Weyl conjugation from `P_J` to `P_S` does
  not change the pairing of a real parameter with a central direction (the relative Weyl group
  fixes `𝔞_G` pointwise).
* `pair_eq_zero_of_mem_relativeRootSpanReal`: the roots vanish on `𝔞_G`.
* `levelProjection_mem_relativeCentralDirections`: the projection `T ↦ T_G` lands in `𝔞_G`.
* `complexParameterPairing_weylParameter_central`: `⟨wλ + w'λ̄', Z_S⟩ = 0` for `Z ∈ 𝔞_G`.
* `complexParameterPairing_weylParameter_sub_levelProjection`:
  `⟨wλ + w'λ̄', (T − T_G)_S⟩ = ⟨wλ + w'λ̄', T_S⟩`. This identity at zero twist removes `T_G`
  from the exponential of the factorized summands.
* `characterAnnihilator_relativeCentralDirections`: the real root span is the annihilator of
  `𝔞_G`.
* `restrictToTorus_realWeylParameter_sub_mem`: a Weyl conjugation does not change the
  component of a real parameter in `𝔞_G^*`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The real span of the relative roots pairs trivially with the central directions. -/
theorem pair_eq_zero_of_mem_relativeRootSpanReal {x : Vstar T} {y : V T}
    (hx : x ∈ relativeRootSpanReal i) (hy : y ∈ relativeCentralDirections i) :
    pair T x y = 0 := by
  refine (Submodule.span_le.mpr ?_ :
      relativeRootSpanReal i ≤ ((pair T).flip y).ker) hx
  rintro _ ⟨a, ha, rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [LinearMap.flip_apply, ← eval_eq_pair]
  exact (mem_relativeCentralDirections i y).mp hy a ha

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- `T_G ∈ 𝔞_G`: the projection to the central directions along the coroots of all simple
roots. -/
theorem levelProjection_mem_relativeCentralDirections (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (H : V T) :
    ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) H ∈
      relativeCentralDirections i := by
  rw [← ArthurRelative.aSpace_simpleRelativeRoots hG hi hν]
  exact ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν subset_rfl H

/-- A Weyl conjugation `(w, c)` from `P_J` to `P_S` does not change the pairing of a real
parameter with a central direction: `⟨σ(μ)|_T, Z⟩ = ⟨μ|_T, Z⟩` for `σ = realWeylParameter l_J c π`
and `Z ∈ 𝔞_G`. -/
theorem pair_restrictToTorus_realWeylParameter_central (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {J S : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (hS : S ⊆ simpleRelativeRoots i ν)
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J}
    (hw : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w c)
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J)) {Z : V T}
    (hZ : Z ∈ relativeCentralDirections i) :
    pair T (restrictToTorus F i ν S (realWeylParameter (Standard.leviToParabolic i ν J) c π y))
        Z =
      pair T (restrictToTorus F i ν J y) Z := by
  obtain ⟨u, -, -, hu⟩ := exists_relativeWeyl_of_isWeylConjugation i ν hG hi hν hJ hS π hπ hw
  have hfix := (relativeSplitCentralDirections F G hG T i hi).2.2.2.2.2.1 u Z hZ
  rw [hu y]
  conv_lhs => rw [← hfix]
  exact RealTorusSpace.pair_relativeWeyl i u _ Z

/-- **Central components of the main-term exponents.** Let `(w, c)` and `(w', c')` be Weyl
conjugations from `P_J` and `P_{J'}` to `P_S`, let `μ`, `μ'` be real parameters of `P_J`,
`P_{J'}` whose restrictions to the torus differ by an element of the real root span, and let
`Z ∈ 𝔞_G`. Then `Λ = w(iμ) + w'(conj(iμ'))` pairs trivially with `Z_S`. -/
theorem complexParameterPairing_weylParameter_central (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {J J' S : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (hJ' : J' ⊆ simpleRelativeRoots i ν) (hS : S ⊆ simpleRelativeRoots i ν)
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    {w w' : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J}
    {c' : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J'}
    (hw : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w c)
    (hw' : IsWeylConjugation (Standard.parabolicHom i ν J') (Standard.leviToParabolic i ν J')
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w' c')
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (y' : RealCharacterParameter F (Standard.parabolicScheme i ν J'))
    (hyy' : restrictToTorus F i ν J y - restrictToTorus F i ν J' y' ∈ relativeRootSpanReal i)
    {Z : V T} (hZ : Z ∈ relativeCentralDirections i) :
    complexParameterPairing F (Standard.parabolicScheme i ν S)
        (weylParameter (Standard.leviToParabolic i ν J) c π (imaginaryParameter F _ y) +
          weylParameter (Standard.leviToParabolic i ν J') c' π
            (parameterConj F _ (imaginaryParameter F _ y')))
        (toCharacterDual F i ν S Z) = 0 := by
  rw [parameterConj_imaginaryParameter, map_neg, weylParameter_imaginaryParameter,
    weylParameter_imaginaryParameter, ← sub_eq_add_neg, ← map_sub,
    complexParameterPairing_imaginaryParameter, realParameterPairing_toCharacterDual, map_sub,
    map_sub, LinearMap.sub_apply, pair_restrictToTorus_realWeylParameter_central hG hi hν hJ hS π hπ hw y hZ,
    pair_restrictToTorus_realWeylParameter_central hG hi hν hJ' hS π hπ hw' y' hZ,
    ← LinearMap.sub_apply, ← map_sub, pair_eq_zero_of_mem_relativeRootSpanReal hyy' hZ]
  simp

/-- `⟨Λ, (T − T_G)_S⟩ = ⟨Λ, T_S⟩` for the main-term exponent `Λ = w(iμ) + w'(conj(iμ'))` when
`μ` and `μ'` have equal central components. -/
theorem complexParameterPairing_weylParameter_sub_levelProjection (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i)
    {J J' S : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (hJ' : J' ⊆ simpleRelativeRoots i ν) (hS : S ⊆ simpleRelativeRoots i ν)
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    {w w' : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J}
    {c' : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J'}
    (hw : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w c)
    (hw' : IsWeylConjugation (Standard.parabolicHom i ν J') (Standard.leviToParabolic i ν J')
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w' c')
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (y' : RealCharacterParameter F (Standard.parabolicScheme i ν J'))
    (hyy' : restrictToTorus F i ν J y - restrictToTorus F i ν J' y' ∈ relativeRootSpanReal i)
    (Tp : V T) :
    complexParameterPairing F (Standard.parabolicScheme i ν S)
        (weylParameter (Standard.leviToParabolic i ν J) c π (imaginaryParameter F _ y) +
          weylParameter (Standard.leviToParabolic i ν J') c' π
            (parameterConj F _ (imaginaryParameter F _ y')))
        (toCharacterDual F i ν S
          (Tp - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) Tp)) =
      complexParameterPairing F (Standard.parabolicScheme i ν S)
        (weylParameter (Standard.leviToParabolic i ν J) c π (imaginaryParameter F _ y) +
          weylParameter (Standard.leviToParabolic i ν J') c' π
            (parameterConj F _ (imaginaryParameter F _ y')))
        (toCharacterDual F i ν S Tp) := by
  rw [map_sub, map_sub,
    complexParameterPairing_weylParameter_central hG hi hν hJ hJ' hS π hπ hw hw' y y' hyy'
      (levelProjection_mem_relativeCentralDirections hG hi hν D Tp), sub_zero]

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The real span of the relative roots is the annihilator of the central directions `𝔞_G`. -/
theorem characterAnnihilator_relativeCentralDirections (hi : IsMaximalSplitTorus i) :
    characterAnnihilator (relativeCentralDirections i) = relativeRootSpanReal i := by
  rw [relativeCentralDirections, rootAnnihilator_eq_cocharacterAnnihilator,
    characterAnnihilator_cocharacterAnnihilator hi.isSplitSubtorus.1]
  rfl

/-- A Weyl conjugation `(w, c)` from `P_J` to `P_S` does not change the central component of a
real parameter: `σ(μ)|_T − μ|_T` lies in the real span of the relative roots, for
`σ = realWeylParameter l_J c π`. -/
theorem restrictToTorus_realWeylParameter_sub_mem (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {J S : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (hS : S ⊆ simpleRelativeRoots i ν)
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J}
    (hw : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w c)
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
    restrictToTorus F i ν S (realWeylParameter (Standard.leviToParabolic i ν J) c π y) -
      restrictToTorus F i ν J y ∈ relativeRootSpanReal i := by
  rw [← characterAnnihilator_relativeCentralDirections hi, mem_characterAnnihilator]
  intro Z hZ
  rw [map_sub, LinearMap.sub_apply,
    pair_restrictToTorus_realWeylParameter_central hG hi hν hJ hS π hπ hw y hZ, sub_self]

end Langlands.Global
