# Proof of the signed compact tests

`signedTests` proves `SignedTestsStatement` from
`Langlands.Endoscopy.Generic.SignedTests`. It uses `signedSplitting`
(module `SignedSplittingProof`), `signedFiltration` (module
`SignedFiltrationProof`), `signedOrbitModulus`, `signedOrbitSection` and
`signedGermOrbits` (the latter in module `SignedGermOrbitsProof`, which
imports the other two) and `normalizedPatch` (module `NormalizedPatchProof`).
Three private lemmas in the namespace `SignedTests` do the bookkeeping.

## Removing the triangular coordinates

`SignedTestsStatement` gives the Lie space as an abstract space $T$ with an
injective linear map $i$ onto the matrices $v$ with signed adjoint
$S(v)=-v$, while `SignedFiltrationStatement` works with a linear
equivalence $((X\times Y)\times T)\simeq M_{n+1}(E)$. The lemma
`SignedTests.coordinates` builds such an equivalence with last factor $T$.

The image condition says that the range of $i$ is
`signedFixed σ (n+1)`, the kernel of $S+1$. So $i$ corestricts to a map
$e\colon T\to$ `signedFixed`, which is injective because $i$ is and surjective
by the image condition; it is therefore a linear equivalence. Let
$J_0$ and $q_0$ be the equivalence and the endomorphism of `signedFixed`
from `signedSplitting`, and put $J=J_0\circ(\mathrm{id}_{X\times Y}\times e)$
and $q=e^{-1}\circ q_0\circ e$. The sum formula $J_0((x,y),t)=x+y+t$ gives
$J(0,v)=i(v)$, hence $J(0,z)=i(z)$, which is the opposite unit shift. The
two coordinate formulas of `signedSplitting` for $S$ and for the strict
upper projection $P$ transfer through $e$: $S(J(y))=-J(-y_1,y_2)$, and
$J((y_{1,1},0),q(y_2))=P(J(y))$ because $e(e^{-1}(q_0(e\,y_2)))=q_0(e\,y_2)$.
The lemma also returns the bound $\dim_F X\le\dim_F Y$ of `signedSplitting`.

## The chart, the push and the isolation criterion

`signedTests` equips $M_{n+1}(E)$ with the elementwise maximum norm, which
is submultiplicative because $E$ is ultrametric
(`UltrametricMatrix.norm_mul_le`); with it the matrices form a complete
normed $F$-algebra, finite dimensional over $F$ since $E$ is. The spaces
$X,Y$ are finite dimensional over the proper field $F$, hence proper, and
$X\times Y$ carries the module topology. The equivalence $J$ and the map
$q$ are continuous as linear maps between finite-dimensional spaces.

`signedFiltration`, applied to $J$, $q$ and $z$, gives the clopen
conjugation-invariant identity neighbourhood $V$, the chart $f$ with
$0$ in its source, $f(0)=1$, target contained in $V$ and
$\iota(f(v))=\exp(J(0,v))$ on the source,
the symmetric nondegenerate form $\beta$ given by the signed trace form
on $J(0,\cdot)$, the endomorphism $d$ with
$J(0,d\,w)=A\,J(0,w)-J(0,w)\,A$ for the opposite unit shift $A$, the
compact open subgroup $Z$ of $T$, the unit $s$ with $\|s\|<1$ whose powers
$t_j=s^j$ tend to zero, and the commutator criterion relating $d$, $Z$
and the annihilator of $Z$ for $\beta$. For the given $\mu,\nu,dT$ it gives
the factor $c>0$ with $c\nu$ a two-sided Haar measure, the twisted push $P$
with `TwistedFibers` of denominator $\delta$, the test $u$ of $\mu$-integral
one, and the isolation criterion: compact types isolating $r_0$ with
factor $r=\sqrt{\tau}/\sqrt{\delta}$ exist for every germ whose terms are
square homogeneous, whose other terms avoid $z$ in their supports, and
whose term at $r_0$ satisfies `OrbitPatch` at $z$ along the annihilator
cells. Since $J(0,v)=i(v)$, the exponential formula and the formula for
$\beta$ become the ones of `SignedTestsStatement`.

The remaining global conjuncts are direct. The twist is continuous by
`continuous_glTwist`, $\sigma$ being continuous as an $F$-linear map of
the finite-dimensional space $E$. `signedOrbitModulus` gives continuity of
the action of $H$ on $T$. The action commutes with $F$-scalars because
$i(j\cdot(a v))=\iota(j)\,a\,i(v)\,\iota(j)^{-1}=a\,i(j\cdot v)$ and $i$ is
injective. The modulus $m$ of multiplication by $2$ is positive
(`distribHaarChar_pos`), hence so are $\delta$ and $\tau$.

## Normalizing the orbital term at $z$

Let $\Gamma$ be a germ satisfying `SignedGermData` for $c\nu,i,z,r_0$.
`signedGermOrbits` gives that $\Gamma_{r_0}$ is a quotient orbital
distribution at $z$ for $c\nu$ and that the dimension $\Gamma.\mathrm{dim}$
equals `signedOrbitDimension i z`. Since $i(d\,w)=i(z)\,i(w)-i(w)\,i(z)$,
`signedOrbitModulus` identifies this dimension with the rank of $d$.
`signedOrbitSection` gives that $i(z)$ is nilpotent and a section
$a\colon T\to H$ with $a(z)=1$, continuous at $z$, with $a(v)\cdot z=v$
for $v$ in the orbit of $z$ near $z$.

`normalizedPatch` is applied to the measure $c\nu$, the continuous linear
map $i$, the representation $\rho=\iota$ followed by the inclusion of units
into matrices, the chart $f$, the point $z$, the endomorphism $d$, the
lattice $Z$ and the distribution $\Gamma_{r_0}$. The equivariance
$i(g\cdot z)=\rho(g)\,i(z)\,\rho(g)^{-1}$ follows from the hypothesis on
$i$ and $\iota(g^{-1})=\iota(g)^{-1}$. It gives $b>0$ such that
$b\,\Gamma_{r_0}$ is again a quotient orbital distribution at $z$ for
$c\nu$ and satisfies `OrbitPatch` in dimension $\operatorname{rank} d$ for
every compact open subgroup $B$ meeting the commutator criterion with
respect to $Z$ and every sequence tending to zero. Take $B$ to be the
annihilator of $Z$ for the self-dual pairing character of $\beta$, which
is open and compact by `isSelfDualBicharacter_pairingCharacter`, and the
sequence $t_j$; the commutator criterion is the one of `signedFiltration`.

## The normalized germ

Let $A$ be `normalizeSignedTerm Γ r₀ b`, so $A_{r_0}=b\,\Gamma_{r_0}$ with
coefficient divided by $b$, all other terms unchanged.

* `SignedTests.data`: $A$ satisfies `SignedGermData` for $c\nu,i,z,r_0$
  with the same representatives. Only the quotient formula at $r_0$
  changes, and there the representative is $z$ and $b\,\Gamma_{r_0}$ is
  quotient orbital at $z$.
* `SignedTests.germ`: for every distribution $D$ on $G$,
  `TwistedGerm A R S D` holds if and only if `TwistedGerm Γ R S D` does.
  The regular sum is unchanged term by term: with $\gamma$ the
  coefficient of $\Gamma$ at $r_0$ one has
  $(\gamma/b)\,(b\,\Gamma_{r_0})(R\varphi)=\gamma\,\Gamma_{r_0}(R\varphi)$
  since $b\ne0$, and the other terms and the lower terms are equal.

Applying `signedGermOrbits` to $A$ gives square homogeneity of its regular
and lower terms, the support exclusions at $z$ and linear independence of
the regular terms composed with the Fourier transform $R$. The isolation
criterion of `signedFiltration` for $A$ then needs `OrbitPatch` for
$A_{r_0}=b\,\Gamma_{r_0}$ in dimension $A.\mathrm{dim}=\Gamma.\mathrm{dim}$,
which is the conclusion of `normalizedPatch` above after rewriting the rank
of $d$ as this dimension. It yields the compact types $B_j$ approximating
the upper unipotent group with the standard character, stable, eventually
$\theta$-invariant, and isolating $r_0$ for $A,R,S$ with the factor
$r=\sqrt{\tau}/\sqrt{\delta}>0$.
