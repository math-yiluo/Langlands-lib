# The finite-length Harish-Chandra Grothendieck group

`GKModule R` bundles the two compatible algebraic actions for a linear real
reductive group `R`. It uses `RealReductiveGroup.IsGKModule` for the
compatibility axioms and `GKModule.ofRepresentation` to package actual
smooth \(K\)-finite vectors with the actions specified by
`IsHarishChandraModuleOf`. Submodules and irreducibility refer to the joint
action of \(K\) and \(\mathfrak g_{\mathbb C}\). `IsShortExact` uses maps
intertwining both actions, injectivity on the left, surjectivity on the
right and equality of image and kernel in the middle.

`FiniteLengthHarishChandraModule R` consists of admissible `GKModule R`
objects with both chain conditions on their jointly invariant
subspaces. The two conditions give a composition series on this lattice
by `Langlands.Archimedean.gkCompositionSeries`. The definition
`grothendieckGroup R` takes the free integral module on isomorphism classes
of these objects and imposes \([Y]=[X]+[Z]\) for each short exact sequence
\(0\to X\to Y\to Z\to0\). The map `grothendieckGroup.ofObject R X` sends
the module \(X\) to its class. This presentation expresses the
composition-factor definition of \(R(G)\). In the Jordan–Hölder
description the simple classes form its integral basis, and any object
has the class given by its composition factors with multiplicity.

## Sources

- N. R. Wallach, *Real Reductive Groups I* (1988), §§3.3.1–3.3.5,
  printed pp. 80–81, for the two actions, isomorphisms, admissibility and
  the module of \(K\)-finite smooth vectors.
- D. A. Vogan, *Representations of Real Reductive Lie Groups* (1981),
  Definitions 6.6.1 and 6.6.4 and Proposition 6.6.7, printed pp. 409–416,
  for character classes and decomposition multiplicities.
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour
  les groupes de Lie réductifs. II* (1990), §5.2, printed p. 212, for the
  Grothendieck group of finite-length modules and its use for additive
  virtual characters.
