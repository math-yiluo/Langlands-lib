# Very ample powers of ample modules over an affine base

This module compares ampleness and very ampleness for invertible modules,
using the absolute ampleness predicate `Scheme.Modules.IsAmple` and the
relative predicate `IsVeryAmple` of the pinned `WeilConjectures` package.

- `generatingLocus_iso`: an isomorphism of modules preserves the generating
  locus of a global section.
- `mem_generatingLocus_iff_nonvanishing`: for an invertible module, a global
  section generates the module exactly at the points of its nonvanishing
  locus. The proof identifies the generating locus with the complement of
  the support of the cokernel of the map from the structure sheaf.
- `nonempty_positiveTensorPower_iso_tensorPow`: the positive tensor powers
  formed in the sheaf-of-modules monoidal category agree with the iterated
  powers `L.tensorPow n`. The proof is by induction on `n`, using the
  right unitor and the braiding.
- `exists_isVeryAmple_tensorPow_of_moduleIsAmple`: if `X` is proper over
  `Spec R` and `L` is ample, then some positive power `L.tensorPow d` is very
  ample over `Spec R`. The package theorem
  `Scheme.Modules.IsAmple.exists_immersion_affine_base` gives an immersion
  into projective space over `Spec R` that pulls the first twist back to a
  positive power of `L`. That source is Stacks Project, *Morphisms*, Lemmas
  01VS and 01VT. The immersion is proper because `X` is proper, so it is a
  closed immersion. Uniqueness of left adjoints identifies the
  tensor pullback with the module pullback. The previous item then converts
  the positive tensor power.
- `exists_isVeryAmple_of_moduleIsAmple` is the resulting existence of a
  very ample module.
- `moduleIsAmple_of_isVeryAmple`: conversely, over an affine base a very
  ample invertible module is ample. The pullbacks of the coordinate sections
  of the first twist generate exactly on the preimages of the standard
  affine charts. These preimages are affine because a closed immersion is
  affine. They cover `X`, and with the first tensor power they supply the
  affine nonvanishing opens of the ampleness criterion.
