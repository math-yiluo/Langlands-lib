# Existence from a real twisted space

`Langlands.Endoscopy.MW.realKExistence` proves `RealKExistenceStatement`,
the existence result in rational coordinates for Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.11, pp. 15–17.
The main input developed here is `realImageFinite`, the finiteness of the
projected cohomology set associated to a real component.

## A compatible matrix realization

Start with a closed linear representation over $\mathbb R$ by
`affineLinearEmbeddingStatement`. Its map on complex points intertwines
precomposition by conjugation on the test scheme with entrywise conjugation
$\sigma$, by `affineMatrix_naturality`. Base change to $\mathbb C$ preserves
reductivity and the closed immersion. `baseRange` identifies the range on
complex points with that of this base change by the equivalence of points.

`SelfAdjointRealization.exists_posDef_form` supplies a positive definite
Hermitian form for which the image is closed under adjoints. Since the image
is conjugation stable, `exists_real_form` gives such a form $m$ fixed by
$\sigma$. The positive square root $s$ of $m$ is also fixed by uniqueness.
Conjugate the representation by $s$. It still intertwines conjugation and now
has image stable under ordinary adjoints. Its range agrees with that of the
closed complex representation `positiveFormConjugate`, so it is closed and
polynomially defined. The original closed embedding and conjugation by $s$
give injectivity.

## From matrix representatives to the index set

Choose an $\mathbb R$-isomorphism $e$ of the algebraic closure with
$\mathbb C$. `barEquiv` identifies the two groups of points by precomposition
with the associated spectrum map. The conjugation $\tau$ transported along
$e$ squares to the identity. Every element of the absolute Galois group is
$1$ or $\tau$ by `Complex.real_algHom_eq_id_or_conj`. The point equivalence
intertwines their actions by functoriality of the spectrum.

Apply `matrixCocyclesFinite` to the normalized range. Pulling its finite set
back by the injection of geometric points gives a finite set $S$ in the
original group. A projected cocycle has value $1$ at the identity and value
$g$ satisfying $\tau g=g^{-1}$ at $\tau$. Thus some twist of $g$ by an
element $a$ of the whole group lies in $S$. Choose one such element of $S$
for each quotient class using a representative. If twists by $a$ and $b$
coincide, then $b^{-1}a$ witnesses equality of the projected classes at
$\tau$, hence everywhere. This injects `FixedClasses` for the identity
automorphism into $S$.

Finally `realFamily` applied to `realPureChart` and this finiteness gives an
ordinary K-group through the prescribed component. Its remaining conclusions
give ordinary existence for each real connected reductive group and twisted
existence for any chosen real automorphism.
