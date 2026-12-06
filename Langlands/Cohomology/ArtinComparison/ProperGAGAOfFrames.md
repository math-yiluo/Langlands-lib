# Proper GAGA for finite locally free algebras from frames and global sections

`ProperFiniteLocallyFreeGAGAOfFramesStatement` states an implication
between three statements of the Library:

- `ProperAnalyticAlgebraFrameAtlasStatement` (module `ProperGAGAFrames`):
  on the complex points of a smooth proper complex scheme `R`, every finite
  locally free analytic algebra `s : complexHolomorphicSheaf R ⟶ A` has an
  algebraic frame atlas. This is a family of affine opens covering
  `R`, with holomorphic frames of `A` over their complex loci whose
  transition matrices are analytifications of regular functions.
- `ProperAlgebraicCocycleSectionsStatement` (module `ProperGAGAFrames`): if
  `g` is a cocycle of matrices of regular functions on an open cover of such
  an `R`, then every family of holomorphic vectors that transforms by the
  analytifications of `g` consists of analytifications of regular functions.
- `ProperFiniteLocallyFreeGAGAStatement` (module
  `ProperFiniteLocallyFreeGAGA`): every finite locally free analytic algebra
  on such an `R` comes from a finite flat `R`-scheme `B`, with section and
  fibre comparisons over every open subscheme of `R`.

The statement says that the first two statements together imply the third.

## Mathematical origin

The deduction is the classical one in SGA 1, Exposé XII, Théorème 4.4 and
Corollaire 4.6. Serre's GAGA (n° 12, Théorèmes 1–3) is used there in two
ways. First, a coherent analytic sheaf on `R^an` is the analytification of an
algebraic coherent sheaf. If it is locally free, so is the algebraic sheaf,
since `O^an` is faithfully flat over `O`. This is the content of the frame
atlas statement, in coordinates. Second, the analytification of global
sections is bijective (SGA 1, XII, Corollaire 4.3 with `p = 0`). This is the
cocycle statement, for the locally free sheaf with transition matrices `g`.
Applied to the sheaves of homomorphisms `E ⊗ E → E` and `O → E`, it makes
the algebra structure algebraic. The relative spectrum of the resulting
locally free algebra is the finite flat scheme `B`.
