# Away levels from `ℓ`-adic frames reducing to torsion sections at a lattice basis

`Langlands/Shimura/PEL/HarrisAwayFrameGlobalLevel.lean` builds away level
structures (`awayLevelOfLevelAt`) of an integral Harris tuple \(X\) from
\(\ell\)-adic frames whose \(\ell_0\)-adic value at every vector \(y\) of the
\(\mathbb Z_{\ell_0}\)-span of a lattice has an integral lift whose
level-\(\ell_0^N\) coordinate is the value of a torsion section `σ y` over the
whole base \(S\). This module supplies the function `σ` and the lifts when the
lattice is spanned by a basis \(b\) of \(A\). It suffices to give torsion
sections \(w_i\) over \(S\) and lifts at the basis vectors \(1\otimes b_i\);
`σ y` is the combination of the \(w_i\) with the
\(\mathbb Z_{\ell_0}\)-coordinates of \(y\).

## Coordinates in the span of a basis

In the namespace `Langlands.Global.PrimeToFiniteAdeleCoordinates`, let \(b\)
be a basis of a \(\mathbb Q\)-vector space \(V\) indexed by a finite type
\(\kappa\), and let \(\ell\) be a prime. Write \(\Lambda_\ell\) for the
\(\mathbb Z_\ell\)-span in \(\mathbb Q_\ell\otimes V\) of the lattice
`Submodule.span ℤ (Set.range b)` (`Algebra.PadicLattice.padicSpan`).

- `padicCoord b ℓ y i`: for \(y\in\Lambda_\ell\), an element of
  \(\mathbb Z_\ell\) mapping to the \(i\)-th coordinate of \(y\) in the basis
  `b.baseChange ℚ_[ℓ]` of \(\mathbb Q_\ell\otimes V\), chosen by the
  Library's `mem_padicSpan_iff`.
- `algebraMap_padicCoord`: the image of `padicCoord b ℓ y i` in
  \(\mathbb Q_\ell\) is that coordinate.
- `sum_padicCoord_smul`: \(\sum_i \mathrm{padicCoord}(y)_i\,(1\otimes b_i)=y\),
  the coordinate expansion in the base-changed basis.

## Level sections and the lifting criterion

Throughout, \(p\) is prime, \(X\) is an integral Harris tuple over a scheme
\(S\) over `PrimeLocalRingOfIntegers K p`, a retained place \(v\) is an
element of `PrimeToFinitePlace p`, and \(\ell=\) `placePrime p v`. The
\(\mathbb Z_\ell\)-module structure on level-\(\ell^N\) torsion is the one
through \(\mathbb Z_\ell\to\mathbb Z/\ell^N\).

- `X.levelSectionOfBasis v N b w y`: for a basis \(b\) of \(A\), torsion
  sections `w i` in `Level X.abelian.toGrp (Over.mk (𝟙 S)) (ℓ ^ N)` and \(y\)
  in \(\Lambda_\ell\), the section \(\sum_i \mathrm{padicCoord}(y)_i\,w_i\).
- `X.levelAt_smul v N a c x`: for \(c\in\mathbb Z_\ell\), the value at a
  geometric point \(a\) of \(c\cdot x\) is \(c\) times the value of \(x\).
  The restriction along \(a\to S\) is additive, hence
  \(\mathbb Z/\ell^N\)-linear.
- `X.primeFrame_smul a v f c y` (this and the next result assume
  `[QuasiSeparatedSpace S]`): an \(\ell\)-adic frame \(f\) at \(a\)
  (`PrimeWeilHom0Frame`, for an actual homomorphism `pol` from the abelian
  scheme to its dual) satisfies
  \(f(c\,y)=c\,f(y)\) for \(c\in\mathbb Q_\ell\). The frame is linear over
  \(A\otimes\mathbb Q_\ell\). The element \(1\otimes c\) acts on the source by
  \(c\) (`scalarExtensionAlgebraModule_one_tmul_smul`). On the rational
  \(\ell\)-adic Tate module it acts by \(c\) followed by the action of
  \(1\in A\) (`primeTateAlgebraAction_tmul`). That action is the identity
  (`Tate.PrimeAdic.rationalHomMap_identity`).
- `X.exists_lift_levelAt_of_basis v₀ N b w frame hbasis a y`: let `frame a v`
  be \(\ell\)-adic frames at every geometric point \(a\) and retained place
  \(v\), and fix a retained place \(v_0\) with prime \(\ell_0\). Assume
  (`hbasis`) that at every geometric point \(a\) and for every \(i\),
  `(frame a v₀).1 (1 ⊗ b i)` has an integral \(\ell_0\)-adic lift \(z_i\)
  whose level-\(\ell_0^N\) coordinate is `X.levelAt a _ (w i)`. Then for
  every \(y\in\Lambda_{\ell_0}\), `(frame a v₀).1 y` has an integral lift
  whose level-\(\ell_0^N\) coordinate is
  `X.levelAt a _ (X.levelSectionOfBasis v₀ N b w y)`. The lift is
  \(\sum_i \mathrm{padicCoord}(y)_i\,z_i\). Its rational image is
  `(frame a v₀).1 y` by `sum_padicCoord_smul` and `primeFrame_smul`. Its
  level coordinate is the asserted value because the evaluation map and the
  restriction to \(a\) are \(\mathbb Z_{\ell_0}\)-linear (`levelAt_smul`).

## The away level

- `X.awayLevelOfBasis hAway compatibility pol hX frame b integral hint hpol
  hiso U v₀ N hU w hbasis`: an away level structure `X.AwayLevel hAway
  compatibility U`. It is `awayLevelOfLevelAt` for the lattice
  `Submodule.span ℤ (Set.range b)` (a full lattice by
  `Algebra.PadicLattice.isLattice_span_basis`), with
  `σ := X.levelSectionOfBasis v₀ N b w` and `hlev` given by
  `exists_lift_levelAt_of_basis`. The remaining data are those of
  `awayLevelOfLevelAt` for that lattice. The actual polarization `pol`
  (`hpol`) satisfies `X.polarization = homToHomP p pol` (`hX`) and is a
  prime-to-\(\ell\) quasi-isogeny at almost every retained place (`hiso`).
  The Hodge PEL form is integral on the lattice (`hint`). For every frame,
  the preimage of the integral \(\ell\)-adic image is the
  \(\mathbb Z_\ell\)-span of the lattice (`integral`). By `hU`, the elements
  of the tame level \(U\) are exactly the tame points whose right
  multiplication preserves the integral away source of the lattice and is
  congruent to the identity on it modulo \(\ell_0^N\). The definition
  assumes `[QuasiSeparatedSpace S]`, `[FiniteDimensional ℚ A]`,
  `[Nontrivial A]` and `[IsLocallyNoetherian S]`.
- `awayLevelOfBasis_orbit`: its orbit at a geometric point \(a\) is the
  \(U\)-orbit of the away frame assembled from the frames at \(a\)
  (`awayFrameOfGeometric`).

## Origin

In R. Kottwitz, Points on some Shimura varieties over finite fields,
J. Amer. Math. Soc. 5 (1992), §5, pp. 390–391, a prime-to-\(p\) level
structure on an abelian scheme over a connected base is a \(K^p\)-orbit of
similitudes of the rational away Tate module that is fixed by the
fundamental group. The Library formalizes this as `AwayLevel`. This module is
derived content. Following `HarrisAwayFrameGlobalLevel`, it obtains the
fundamental-group condition for the principal congruence level modulo
\(\ell_0^N\) of the lattice spanned by a basis. It requires only finitely many
torsion sections over the base, one for each basis vector, as in a full level
structure in the Library (`PolarizedFiniteLevel.FullLevel`, a tuple of torsion
sections). The module does not construct the frames, the sections `w i`, or
the lifts in `hbasis`.
