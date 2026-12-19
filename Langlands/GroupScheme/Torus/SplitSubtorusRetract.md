# Split subtori with a retraction, from a direct summand of the cocharacters

This module realizes a direct summand `L` of the cocharacter lattice `X_*(S)` of a split
torus `S` over a field `F` as a split torus `A` with a homomorphism `A → S` identifying
`X_*(A)` with `L`, together with a retraction `S → A`. It also records the basic facts that
homomorphisms out of a split torus are determined by, and can be built from, their effect on
cocharacters.

These are standard facts on split tori: the category of split tori over `F` is
anti-equivalent to the category of finitely generated free abelian groups via the character
lattice, and equivalent to it via the cocharacter lattice (see for instance Borel, *Linear
Algebraic Groups*, §8, on diagonalizable groups and split tori). The
module proves the parts it needs directly from the coordinate description of
`splitTorus.commGroupScheme B I`.

## Main declarations

Throughout, `B = Spec F` and tori are commutative group schemes over `B`.

* `SplitSubtorusRetract.homOfCocharacterMap e f`: for a split torus `A` with a coordinate
  isomorphism `e : A ≅ 𝔾_m^I` and a `ℤ`-linear map `f : X_*(A) → X_*(C)`, the homomorphism
  `A → C` that sends `x` to `∑ᵢ f(eᵢ)(xᵢ)`, where `eᵢ` is the `i`-th coordinate cocharacter.
  `comp_homOfCocharacterMap` proves `ν ≫ homOfCocharacterMap e f = f ν` for every
  cocharacter `ν`, and `SplitSubtorusRetract.hom_ext_of_cocharacters` proves that two
  homomorphisms `A → C` agreeing on all cocharacters are equal (because
  `∑ᵢ projᵢ ≫ singleᵢ = 𝟙`).
* `IsSplitTorus.hom_ext_of_cocharacters_over_field`, `IsSplitTorus.exists_hom_of_cocharacterMap`: the same
  two facts for any `A` with `IsSplitTorus A.toGrp`, using the coordinate isomorphism chosen
  from the definition of `IsSplitTorus`.
* `IsSplitTorus.free_finite_cocharacterLattice`: `X_*(A)` is a free `ℤ`-module of finite rank.
* `exists_retraction_ker φ`: for a `ℤ`-linear map `φ : M → N` with `M` finitely generated and
  `N` torsion-free, the kernel of `φ` has a linear retraction `π : M → ker φ`
  (`π x = x` on the kernel). The range of `φ` is a finitely generated torsion-free, hence
  free, `ℤ`-module, so `φ` onto its range has a section `s`, and `π = id − s ∘ φ`.
  Applied to `φ = σ_* − id` on `X_*(S)`, it shows that the fixed cocharacters of an
  automorphism form a direct summand.
* `SplitSubtorusRetract L` (structure): a split torus `torus`, a linear equivalence
  `latticeEquiv : X_*(torus) ≃ L`, a homomorphism `hom : torus → S` with
  `ν ≫ hom = latticeEquiv ν` for every cocharacter `ν` (`hom_cocharacter`), and a homomorphism
  `retraction : S → torus` with `hom ≫ retraction = 𝟙` (`hom_retraction`).
  Its lemmas:
  * `cocharacter_mem`, `exists_cocharacter`, `cocharacter_injective`: composition with `hom`
    maps `X_*(torus)` bijectively onto `L`;
  * `retraction_hom_of_cocharacters`: a homomorphism `h : C → S` from a split torus whose
    cocharacters all lie in `L` satisfies `(h ≫ retraction) ≫ hom = h`, so it factors
    through `hom`;
  * `mono_hom`: the underlying morphism of schemes of `hom` is a monomorphism, since it has
    a left inverse.
* `IsSplitTorus.splitSubtorusRetract hS L π hπ`: for a split torus `S` and a submodule `L` of
  `X_*(S)` with a linear retraction `π : X_*(S) → L`, a `SplitSubtorusRetract L`.

## Construction of `IsSplitTorus.splitSubtorusRetract`

Choose coordinates `S ≅ 𝔾_m^I`, so `X_*(S) ≅ ℤ^I`. A submodule of a free module of finite
rank over the principal ideal domain `ℤ` is free (`Submodule.basisOfPid`); let `J` index a
basis of `L` and put `A = 𝔾_m^J`, with `latticeEquiv : X_*(A) ≅ ℤ^J ≅ L`. The homomorphism
`hom : A → S` is `homOfCocharacterMap` of the inclusion `X_*(A) ≅ L ⊆ X_*(S)`, and
`retraction : S → A` is `homOfCocharacterMap` of `latticeEquiv⁻¹ ∘ π`. On a cocharacter `ν`
of `A`, `ν ≫ hom ≫ retraction = latticeEquiv⁻¹ (π (latticeEquiv ν)) = ν` because `π` is the
identity on `L`; hence `hom ≫ retraction = 𝟙` by `SplitSubtorusRetract.hom_ext_of_cocharacters`.

The index type `J` is `ULift (Fin r)` for the rank `r` of `L`, so that `A` lives in the same
universe as `F`.
