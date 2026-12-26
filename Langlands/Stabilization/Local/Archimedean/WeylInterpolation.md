# Weyl interpolation of finitely many induced characters

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.6, printed pp. 1071–1073 (PDF pp. 511–513), first reduce the auxiliary
lemma to the equalities (3) for induced characters. `WeylInterpolationStatement`
is the interpolation argument at this stage, including the construction of the
exceptional set and the averaging of (4). It assumes the relevant Paley–Wiener
realization and closure properties.

## Spectral parameters

Let $W$ be a finite group acting complex-linearly on $E$, let $U\le W$ and let
$e:V\to E$ be linear. The model for $W$ is the Weyl group at the minimal Levi,
and $U$ is the corresponding Weyl subgroup in $M$. Use a common ambient parameter
space $E$ for the spectral parameters of the various Levis. Take
$V=\mathcal A_{\tilde M,\mathbb C}^*$ and $Z=\mathcal A_{\tilde G,\mathbb C}^*$
inside $V$, with $e$ the parameter inclusion. Assume that every $w\notin U$ moves
some $e(z)$ and that all of $W$ fixes $e(Z)$ pointwise.

The set $X$ of labels carries a $W$-action and an equivariant parameter map
$\operatorname{coord}:X\to E$. In IX.5.6 a label is a triple of Levi, elliptic
distribution and parameter. For each index $j$ in a finite set and each twist
$z\in V$ the prescribed label $s_j(z)$ has parameter $\mu_j+e(z)$. This is the
label in (3). Repeated labels are allowed.

## Statement

There exists a finite set $H$ of proper affine subspaces of $V$, each invariant
by translation by $Z$ (`CentralArrangement`), with the following property for
any $z$ outside their union.

Let $B\subseteq\mathbb C^X$ be a submodule stable under precomposition with the
$W$-action and multiplication by linear forms of the parameter. Here $B$ models
the growth, analyticity and linearity conditions on the spectral families before
imposing Weyl invariance. Let $\mathrm{pw}:G\to\mathbb C^X$ realize every
$W$-invariant element of $B$, with $G$ standing for the space of invariant test
classes on $\tilde G$. For every $U$-invariant $f\in B$ there exist $h\in B$
and $a\in G$ satisfying
\[
 \mathrm{pw}(a)(x)=|U|^{-1}\sum_{w\in W} h(w x),\qquad
 \mathrm{pw}(a)(s_j(z))=f(s_j(z))\quad\text{for every }j.
\]
The first formula uses `leviAverage`. In MW the input $f$ is the $M$-spectral
family of the prescribed test class, extended by zero as in (2). This is one of
the allowed inputs. The twist in the lemma is imaginary. Lean permits any twist
for which these data are supplied.

## Derivation and scope

One may exclude all loci $w(\mu_j+e(z))=\mu_k+e(z)$ for $w\notin U$. This may
exclude more points than the construction of MW, which also matches Levi labels.
Even with this enlargement, the hypotheses on $W$ make each locus proper and
translation invariant as required. The empty affine subspace is allowed.
Outside the union the parameters obtained by applying $U$ to the samples are
disjoint from those obtained by applying $W\setminus U$. Finite polynomial
interpolation separates the two sets, and the stability of $B$ permits the
multiplication in (4). The $|U|$ equal surviving terms explain the normalization.

The statement does not supply the decomposition of tempered distributions into
induced characters, the ambient parameter embeddings for a particular group,
or the Paley–Wiener inputs. The finite type and unstable refinements on printed
pp. 1073–1074 are separate from this assertion.
