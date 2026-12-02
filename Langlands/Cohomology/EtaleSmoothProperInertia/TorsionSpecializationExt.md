# The specialization isomorphism on `Ext` groups for torsion coefficients over any commutative ring

The module `Langlands.Cohomology.EtaleSmoothProperInertia.TorsionSpecializationExt`
extends the specialization statement of [SpecializationExt](SpecializationExt.md)
from coefficient rings killed by `N` to sheaves of modules over an arbitrary
commutative ring `Λ : Type (u + 1)` that are killed by `N`. Mathematically this is again the
specialization part of Milne, *Étale cohomology* (1980), VI, Corollary 4.2
(printed p. 230), with coefficients a finite locally constant sheaf whose
torsion is invertible on the base.

## Declarations

- `constantRingIsoFreeSheafTerminal`: the constant sheaf `Λ_X`
  (`Sheaf.constantRing`) is the free sheaf of `Λ`-modules (`Etale.freeSheaf`) on
  the terminal object `⊤_ X.Etale`. It is the composite of two isomorphisms from
  weil-conjectures (module `WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Coproducts`
  and its imports): `Etale.constantSheafIsoFreeSheafFinalObject`, which identifies
  `Λ_X` with the free sheaf on the final object `Etale.finalObject X`, and the
  free sheaf functor applied to the unique isomorphism between the final object
  and `⊤_ X.Etale` (`Etale.isTerminalFinalObject`, `IsTerminal.uniqueUpToIso`).
- `bijective_mapExactFunctor_upperStar_of_smooth_of_isProper_of_torsion`: let
  `R` be strictly henselian local and `π : X ⟶ Spec R` smooth and proper. Let
  `t : Spec Ω ⟶ Spec R` be a geometric point with base change `h : X_t ⟶ X`, and
  `N ≠ 0` an integer invertible in `R`. Let `F` be a sheaf of `Λ`-modules on
  `X_ét` whose underlying abelian sheaf is killed by `N` and whose underlying
  sheaf of sets is finite locally constant (`Scheme.IsSetFLC`). Then pullback
  along `h` is bijective on every `Ext^n(Λ_X, F)`.

## Proof

`X` and `X_t` are quasi-compact and quasi-separated, being proper over affine
schemes; properness of `X_t ⟶ Spec Ω` is base change of `π`. The underlying
abelian sheaf of `F`, being killed by `N`, is the underlying abelian sheaf of a
sheaf `F'` of `ULift (ZMod N)`-modules (weil-conjectures'
`exists_module_sheaf_of_nsmul_id_eq_zero`). `F'` has the same underlying sheaf
of sets, so it is finite locally constant (`IsFiniteLocallyConstantSheafOfTypes.of_iso`)
and hence locally constant as a sheaf of modules
(`Scheme.IsFiniteLocallyConstantSheaf.of_forget`). Since `N = 0` in `ZMod N`,
`bijective_mapExactFunctor_upperStar_of_smooth_of_isProper` applies to `F'`. By
`bijective_mapExactFunctor_upperStar_iff_forget₂` of
[RingChangeExt](RingChangeExt.md), applied once over `ULift (ZMod N)` and once
over `Λ`, both statements are equivalent to bijectivity on `Ext^n(ℤ_X, -)` of the
common underlying abelian sheaf.
