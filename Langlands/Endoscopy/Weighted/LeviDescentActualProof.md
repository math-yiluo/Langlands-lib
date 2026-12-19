# Proof of the actual Levi descent of the weighted Lie integral

`leviDescentActual` proves `LeviDescentActualStatement` of the module
`Langlands.Endoscopy.Weighted.LeviDescentActual`: the Levi descent of the
weighted Lie integral of the unit test of the integral Lie lattice in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.4, p. 146 after display (4) to p. 147. The theorem carries the
statement's universe parameters in the statement's order.

The proof has two parts. `leviDescentActual_of` derives the statement from seven
structural statements, taken as hypotheses:

- `LeviIwasawaStatement` (`Langlands.Endoscopy.Weighted.LeviIwasawa`), the
  quotient Iwasawa formula \(dg = dl\,du\,dk\);
- `UnipotentPushforwardStatement`
  (`Langlands.Endoscopy.Weighted.UnipotentPushforward`), the change of variables
  \(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\) with factor
  \(|\det(\mathrm{ad} Z \mid \mathfrak u)|^{-1}\);
- `UnipotentHaarStatement` (`Langlands.Endoscopy.Weighted.UnipotentHaar`), the
  normalized Haar measures \(du\), \(dN\) and the compact open lattice
  \(\mathfrak k\);
- `LeviBracketStatement` (`Langlands.Endoscopy.Weighted.LeviBracket`):
  \(\mathrm{ad}(e z)\) preserves \(\mathfrak u\) and \(\bar{\mathfrak u}\);
- `LeviKillingPairingStatement`
  (`Langlands.Endoscopy.Weighted.LeviKillingPairing`): the Killing form pairs
  \(\mathfrak u\) and \(\bar{\mathfrak u}\) perfectly;
- `LeviLatticeStatement` (`Langlands.Endoscopy.Weighted.LeviLattice`), the
  splitting of a lattice in good position;
- `LeviLatticeActualStatement`
  (`Langlands.Endoscopy.Weighted.LeviLatticeActual`): the decomposition
  \(\mathfrak g = e\mathfrak l \oplus \mathfrak u \oplus \bar{\mathfrak u}\) and
  the good position of \(\mathfrak k\).

`leviDescentActual` applies `leviDescentActual_of` to the Library's proofs of
these seven statements, all in the namespace `Langlands.Endoscopy.Weighted`:
`LeviIwasawaProof.leviIwasawa` (module
`Langlands.Endoscopy.Weighted.LeviIwasawaProof`),
`UnipotentPushforward.unipotentPushforward` (`UnipotentPushforwardProof`),
`unipotentHaar` (`UnipotentHaarProof`), `leviBracket` (`LeviBracketProof`),
`leviKillingPairing` (`LeviKillingPairingProof`), `leviLattice`
(`LeviLatticeProof`, with its three universe parameters all set to `u`) and
`leviLatticeActual` (`LeviLatticeActualProof`). Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## The reduction

`leviDescentActual_of` applies `leviDescent` (`LeviDescentStatement`, module
`Langlands.Endoscopy.Weighted.LeviDescentProof`) to the following data. Write
\(\lambda\) for `M.genericCocharacter χ` and \(L = Z_G(\lambda)\) for
`M.cellLevi χ`.

- \(\mathfrak g\) = `RationalLie.Space G` and \(\mathfrak l\) =
  `RationalLie.Space (M.cellLevi χ)`, with the module topology and its Borel
  σ-algebra. `ModuleTopology.continuousAdd` makes addition measurable.
- \(e\) = `GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F` and
  \(f\) = `GroupScheme.rationalPoints.map (M.cellLeviHom χ)`.
- \(U\) = the rational points of the unipotent subgroup functor of
  \(\lambda\), \(K\) = `M.integralPoints`, \(du\) from `UnipotentHaarStatement`,
  and \(dk\) the restriction `dg.comap Subtype.val` of \(dg\) to \(K\).
- \(\mathfrak n\) = `unipotentLie M χ` with the measure \(dN\) from
  `UnipotentHaarStatement`, and the lattice
  \(\mathfrak k\) = `RationalLie.lattice M`.

The hypotheses of `leviDescent` are obtained as follows.

1. **Equivariance.** `smul_targetMapLieHom` proves
   \(f(m)\cdot e(y) = e(m\cdot y)\) for any morphism of affine group schemes over
   a field, from `lieKernelHomLinear_adjoint` and `sectionsCoeffEquiv_target`.
2. **Affineness of the unipotent radicals.** `unipotentScheme_isAffineHom`
   proves that the structure morphism of `unipotentScheme ν` is affine. The
   inclusion `unipotentHom ν` is a closed immersion
   (`isClosedSubgroup_unipotentHom`), and its composite with the affine structure
   morphism of `G` is that structure morphism.
3. **The probability measure on `K`.** `K` is open (`isOpen_integralPoints_localField`),
   hence measurable, so `Subtype.val` is a measurable embedding and
   \(dk(K) = dg(K) = 1\).
4. **The quotient Iwasawa formula.** `LeviIwasawaStatement` is applied with
   \(H\) the stabilizer of \(e(x)\) in \(G(F)\) and \(H_L\) the stabilizer of
   \(x\) in \(L(F)\). The hypothesis `hstab` gives both inclusions between \(H\)
   and the image of \(H_L\). `leviCoset_out` identifies the coset
   `leviCoset f H H_L hf g p` with the coset of \(f(p_0)\,g\) for the chosen
   representative \(p_0\) of \(p\), which is the form of the Iwasawa formula
   in `LeviIwasawaStatement`.
5. **The lattice.** \(\mathfrak k\) is open by `UnipotentHaarStatement`, hence
   measurable. It is \(K\)-invariant by `RationalLie.smul_mem_lattice`, and
   \(dN(\mathfrak n \cap \mathfrak k) = 1\) by `UnipotentHaarStatement`.
6. **The splitting** \(e z + N \in \mathfrak k \iff e z \in \mathfrak k \wedge
   N \in \mathfrak k\) for \(N \in \mathfrak n\). The set \(\mathfrak k\) is the
   carrier of an additive subgroup, because it is the preimage of `M.lieLattice`
   under a linear equivalence. `LeviLatticeStatement` is applied to this
   subgroup, to \(e\) as a linear map, to \(\mathfrak n\) and to
   \(\bar{\mathfrak n}\), the range of the differential of the unipotent radical
   of `M.genericCocharacter (oppositeCocharacter χ)`. `LeviLatticeActualStatement`
   gives its hypotheses: the disjointness of \(e\mathfrak l\) from
   \(\mathfrak n \oplus \bar{\mathfrak n}\) (from `IsCompl`), the disjointness
   of \(\mathfrak n\) and \(\bar{\mathfrak n}\), and the good position of
   \(\mathfrak k\).
7. **The change of variables.** Fix \(m \in L(F)\) and put
   \(z = m^{-1}\cdot x\), so \(e(z) = f(m)^{-1}\cdot e(x)\).
   - `M.genericCocharacter_opposite χ` identifies the generic cocharacter of the
     opposite of \(\chi\) with the opposite of \(\lambda\). With it,
     `LeviBracketStatement` shows that \(\mathrm{ad}(e z)\) preserves
     \(\mathfrak n\) and \(\bar{\mathfrak n}\), and
     `LeviKillingPairingStatement` gives the perfect Killing pairing of
     \(\mathfrak n\) and \(\bar{\mathfrak n}\).
   - The Killing form is invariant, so \(\mathrm{ad}(e z)\) is skew for it
     (`LieModule.traceForm_apply_lie_apply'`).
   - The centralizer hypothesis moves from \(e(x)\) to \(e(z)\). Rational points
     act by Lie algebra automorphisms (`smul_lie_rational`, from
     `RationalLie.conjugation`). So \([e z, y] = 0\) gives
     \([e x, f(m) y] = 0\), hence \(f(m)\,y = e(w)\) for some \(w\), and
     \(y = e(m^{-1} w)\).
   - `leviDiscriminant` then gives
     \(D(e z) = D(z)\,(-1)^{\dim \mathfrak n} \det(\mathrm{ad}(e z)|_{\mathfrak n})^2\)
     and \(|D(e z)|^{1/2} = |D(z)|^{1/2}\,|\det(\mathrm{ad}(e z)|_{\mathfrak n})|\).
   - The discriminant is invariant under rational points
     (`lieDiscriminant_smul_rational`, the first part of `leviDiscriminant`
     applied to `RationalLie.conjugation`). So \(D(e z) = D(e x) \neq 0\).
     Hence the determinant and \(D(z)\) are nonzero, and \(|D(z)|^{1/2} > 0\).
   - By the same invariance, \(D(z) = D(x)\). So
     \(|D(x)|^{1/2}/|D(e x)|^{1/2} = |\det(\mathrm{ad}(e z)|_{\mathfrak n})|^{-1}\)
     (`ofReal_inv_eq_ratio`). `UnipotentPushforwardStatement` at \(z\) is
     therefore the change-of-variables hypothesis of `leviDescent` at \(m\).
8. **Weights and measurability.** The weight hypothesis and the four
   measurability hypotheses pass unchanged, since `leviCoset` sends the class of
   \(m\) to the class of \(f(m)\,g\) by definition (`leviCoset_mk`).

`leviDescentActual_of` raises `maxHeartbeats` to 800000. The measurable-space
and topology instances on \(\mathfrak n\) come from the local instances of
`UnipotentHaar`, `UnipotentPushforward` and this file. They agree only after
unfolding, and the checks are slow. For the same reason the additive Haar
instance of \(dN\) is passed to `UnipotentPushforwardStatement` explicitly.
