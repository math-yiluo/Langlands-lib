# Galois transport of split torus points and tangent vectors

Let `T` be a commutative group scheme over a field `F`, let `K` be the
separable closure of `F`, and let $T_K$ be the base change of `T` to `K`. An
automorphism $\sigma$ of `K` over `F` acts on the `K`-points of $T_K$ through
the `F`-structure. A point of $T_K$ over `K` is a point of `T` with
coefficients in `K` (`Lie.affineBaseChangeEquiv`), and $\sigma$ acts on these
coefficients (`Lie.affineMap`).

* `torusPoint T σ h` is the transport of a `K`-point `h` of $T_K$. It is
  defined by moving `h` to a point of `T` over `K`, applying $\sigma$ to the
  coefficients, and moving back.
* `torusTangent T σ ξ` is the analogous transport of a tangent vector `ξ` in
  the Lie kernel of $T_K$ (`Lie.kernelBaseChangeEquiv`, `lieKernelMap`).
* `affineBaseChangeEquiv_torusPoint` and `affineBaseChangeEquiv_torusTangent`
  restate the two definitions after moving to points of `T`.
* `torusPoint_character`: for a character $\chi$ of $T_K$,
  $$
    \bigl(\sigma\cdot\chi\bigr)\bigl(\texttt{torusPoint}\,\sigma\,h\bigr)
      =\sigma\bigl(\chi(h)\bigr),
  $$
  where $\sigma\cdot\chi$ is `characterLattice.galoisRepresentation F K T σ χ`.
  The proof evaluates both sides at the Galois test point
  `Lie.galoisTestPoint` of `Langlands.GroupScheme.Lie.RootOrbitCharacterAction`.
* `torusTangent_character` is the same formula for the differential of a
  character at a tangent vector (the dual-number component).
* For a homomorphism `i : T → M` of group schemes over `F`:
  `affineMap_comp_hom` shows that coefficient transport commutes with `i`.
  `smul_torus` shows that the Galois action on `K`-points of `M` carries the
  image of `h` to the image of `torusPoint T σ h`. `galois_toral` shows that
  the Galois action on the Lie algebra of $M_K$
  (`Lie.baseChangeGaloisEquiv`) carries the image of a toral tangent vector
  `ξ` to the image of `torusTangent T σ ξ`.

These are the standard descriptions of the Galois action on the points and
the Lie algebra of a torus defined over `F` and split over `K`: on characters
it is the twisted action $\chi\mapsto\sigma\circ\chi\circ\sigma^{-1}$.
