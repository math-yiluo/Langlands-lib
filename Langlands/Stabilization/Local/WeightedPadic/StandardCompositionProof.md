# Distance-additive composition on a common fixed level

`standardComposition` proves `StandardCompositionStatement` from `StandardOperatorLaws`. For three rational twisted chambers $P,Q,T$ suppose that $Q$ agrees with the endpoints on each root where the endpoints agree. For the three given continued standard families on the full fixed spaces, the proof gives one $s\in\mathbb C^\times$ with
$$
J_{T\mid Q}(b)\circ J_{Q\mid P}(b)=s\,J_{T\mid P}(b)
$$
for every $b$ in the given subset of their common regular locus. The quotient measures may differ between the arrows. The argument also covers repeated chambers.

## From chamber signs to compact operators

Choose one split component of the Levi. `ChamberValuation` gives cocharacters defining the three parabolics and identifies their relative root signs with those of integral rays matching central points in the chambers. `ChamberDistance` uses this comparison to exclude any relative root changing sign twice. This gives the two radical inclusions for distance-additive composition.

Use the first cocharacter as reference. The common embedded Levi gives equality of the centralizers. Enlarge the common compact subgroup to a compact open subgroup. Each chart gives an Iwasawa decomposition with this larger compact subgroup, and containment of the given level implies `FlatLevel` in each chart. Use the first realization to identify the given Levi points with the common dynamic Levi points. This identifies the same inducing representation in all three compact pictures.

`IntertwiningEdge` supplies a starting region for each arrow, shared with the irreducible projections of the inducing representation. The three continuous lifts of the height parameters agree by `HeightLift.unique`. Each region meets the image of the lift. The proof makes no assumption of simultaneous convergence of the three integrals.

## Comparison of the constants

Write $p,q,r$ for the compact numerators in the order $P\to Q$, $Q\to T$, $P\to T$, pulled back along that lift, and $d,e,f$ for the corresponding denominators. The algebraic identity proved in `IntertwiningGallery` is
$$
f\,q p = d e\,g r
$$
with $g\ne 0$. The comparison with represented gallery measures gives the same $g$ on every irreducible projection, which allows the identity to hold for the full inducing representation.

Extract the supplied fractions $A,B,D$ from `IsStandardFamily` and write $i,j,k$ for the corresponding packed embeddings of their fixed blocks. `IntertwiningFraction` compares the compact numerator with each given fraction, on the latter's domain of definition. With nonzero constants $a,b,c$ determined by the individual comparisons, the identities are
$$
p i=d a\, j A,\qquad q j=e b\, k B,\qquad r i=f c\, k D.
$$
Substitution and injectivity of $k$ give $BA=(gc/(ab))D$ wherever all six denominators are nonzero.

## Removing the auxiliary denominators

The three compact denominators have finite Laurent expansions after pullback. Each is nonzero at a point of its starting region. `regular_dense` therefore gives a dense open nonvanishing locus for each in the complex twist space. Their intersection is dense. At a point where the supplied fractions are defined, their denominators stay nonzero nearby and the fractions are continuous there. A failure of the composition identity at that point would persist on a neighborhood, contradicting the identity on the dense intersection. This is `cancel_auxiliary`. Evaluating at the unitary twists gives the result on the specified set, which need have no interior.
