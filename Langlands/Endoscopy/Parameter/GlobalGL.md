# Formal GL parameters and localization

The source is C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`, §2.3 pp. 15–19, particularly (2.3.1)–(2.3.5) and the last two paragraphs on localization. For the enlarged local space and the use of the complex Arthur group see §2.2 pp. 14–15, (2.2.9)–(2.2.10). Names below are in `Langlands.Endoscopy.Parameter.GlobalGL` unless otherwise indicated.

## Global data

For a quadratic extension $E/F$ of number fields, specialize `CuspidalData.Class m` to the isomorphism classes of unitary cuspidal automorphic representations of $\mathrm{GL}_m(\mathbb A_E)$. Equality of labels then means isomorphism. Supply `dual m` as $\mu\mapsto (\mu^c)^\vee$ and its involution law, with $c$ the nontrivial automorphism of $E/F$. The formal definitions use only this graded input. They require no global Langlands group. Realizing the input on the cuspidal spectrum and the association with automorphic representations by isobaric sum and normalized induction are separate problems.

A `Block C` has positive rank $m$, a label in $C(m)$ and positive Arthur dimension $n$. For a global label it denotes the simple parameter $\mu\boxtimes\nu_n$ of degree $mn$, where $\nu_n=\mathrm{Sym}^{n-1}(\mathbb C^2)$. We use the irreducible algebraic factor of dimension $n$. Mok p. 15 says “an algebraic representation” but (2.3.1) uses the single weight string of this irreducible. For example, two copies of the trivial representation would give weights $0,0$ in place of $1,-1$. For $j=0,\ldots,n-1$ the rational list `exponents n` gives

$$\frac{n-1}{2}-j,$$

the exponents of $|\det|_{\mathbb A_E}$ in that order. Subtraction takes place in $\mathbb Q$ so the terminal terms can be negative.

A `FormalSum` is a multiset of blocks. Collecting identical blocks gives the distinct summands of (2.3.3) with `multiplicity` their counts. `degree` sums $mn$ once per occurrence. `OfDegree A N` selects the fibre of total degree $N$, including the empty sum at zero as a formal convention. `dualBlock` changes only the cuspidal label since $\nu_n$ is self-dual. `dual` acts on the entire multiset. `SelfDual` requires equality to this multiset, allowing two-element orbits as in (2.3.4)–(2.3.5). `Elliptic` requires distinct blocks, each fixed. `Generic` tests $n=1$ on every occurrence. The unitary group image condition of §2.4 is separate.

## Components and conjugate duality

`Components A k W` gives one [LocalGL](LocalGL.md) `LClass k W m` per cuspidal class of rank $m$. In the application use the local Langlands parameter of the corresponding local component. For a nonsplit $v$ take $W=W_{E_v}$. For split $v$ identify $E_w$ and $E_{\bar w}$ with $F_v$ and take two families with $W=W_{F_v}$. Use the place type `k` of this local field. `localize` replaces the labels, preserving rank, Arthur dimension and every occurrence, even if different labels coalesce. `localizeSplit` returns the ordered pair of sums for $w,\bar w$. Each has the original degree. The output records formal blocks, without identifying all decompositions that may yield equivalent direct sums.

With [ConjugateDuality](ConjugateDuality.md) data $D$ on $W$, `onL` extends $D.c$ by the identity on the Deligne factor when present. For every pair of representatives $\phi,\rho$ of $x,y$, `DualClasses D x y` requires one invertible $B$ satisfying

$$B\rho(t)=\phi(c(t))^{-\mathsf T}B\qquad(t\in L).$$

At a nonsplit place use conjugation by a Weil lift in the convention $t\mapsto w^{-1}tw$. At a split place use `ConjugationData.untwisted` for ordinary duality between the two components. `Compatible D f g` imposes this relation between $f_m(\mu)$ and $g_m(\mu^*)$. This compatibility of component maps has to be supplied separately from their values. `DualBlocks` matches equal ranks and Arthur dimensions using this relation. `DualSums` uses `Multiset.Rel`, so all occurrences must match up to permutation.

## Comparison on a block

`PlusRep` uses `AHom` with `IsRepresentation`, requiring continuous and elementwise semisimple Weil restriction and joint algebraicity on the special linear factors. `PlusClass` quotients by simultaneous change of basis. This uses the enlarged space $\Psi^+$ of §2.2. No bound on the Weil image of a localized cuspidal parameter is assumed, as emphasized on p. 18.

`RealizesBlock` specifies a single output class for all representatives $\phi$ of the input L-class by the matrix `TensorFormula`

$$\psi(t,a)_{(i,r),(j,s)}=\phi(t)_{ij}\,[X^r]\,(a_{00}+a_{10}X)^{n-1-s}(a_{01}+a_{11}X)^s.$$

Here `finProdFinEquiv` indexes the product basis. The coefficient `arthurEntry` comes from applying $a$ to the monomial $e_0^{n-1-s}e_1^s$ and setting $e_0=1$, $e_1=X$. On $a=\mathrm{diag}(z,z^{-1})$ this gives diagonal entries $z^{n-1-2s}$, explaining the exponent list for $z=|w|^{1/2}$. At infinity $t=w$, and at finite places $t=(w,d)$ with $d$ the Deligne coordinate. Only the last coordinate $a$ acts through this symmetric power.
