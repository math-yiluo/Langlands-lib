# The alternating Weyl double-coset count

The alternating sum of parabolic inductions used in Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires :
un lemme fondamental*, V 9 (printed p. 874), gives a finite Weyl
sum when evaluated on parahoric fixed vectors. Each induced
dimension is the number of minimal representatives for its two
block Weyl subgroups.

`signedWeylDoubleCosetCount` sums first over permutations. For a
given permutation the source condition says that every descent
is a cut of the source shape. If there is a position that is
not a descent, toggling that cut pairs the contributing shapes
with opposite signs. The only possible contribution is the
decreasing permutation, for which the source shape has all
cuts and its sign is one. The inverse of that permutation
increases inside the target blocks exactly when all target
blocks are singletons.
