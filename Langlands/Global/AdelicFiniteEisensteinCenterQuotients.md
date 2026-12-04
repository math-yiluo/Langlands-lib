# A finite coefficient algebra for continued Eisenstein series

## Statement

`FiniteEisensteinCenterQuotientsStatement` fixes a standard parabolic \(P\) of a standard
parabolic family over a number field \(F\), with a parabolic root presentation, a compact
\(K\) that is Iwasawa for \(P\) and maximal compact in \(G(\mathbb A)\), and a matrix
representation \(\rho : G \to \mathrm{GL}_N\) with \(N > 0\) whose underlying morphism of
group schemes is a closed immersion (`IsClosedSubgroup rho`). Its input is a finite family of
square-integrable inducing forms \(v_i\) for \(P\) with respect to \(K\) and \(\rho\)
(\(\rho\) supplies the growth norm in the automorphy condition), together with functions
\(E_i(\lambda, g)\) and subsets \(D_i\) of the complex parameter space. For every \(g\),
the scalar function \(\lambda \mapsto E_i(\lambda, g)\) is meromorphic in linear
coordinates on the whole parameter space, with \(D_i\) an open dense set on which it is
holomorphic (`IsMeromorphicInCoordinatesOn`); for fixed \(i\) the set \(D_i\) is the same
for all \(g\). Separately, for each \(i\) there is a threshold \(R\) such that
\(E_i(\lambda)\) equals the Eisenstein series of \(v_i\) at every \(R\)-regular
parameter \(\lambda\).

It provides a finite-dimensional commutative complex algebra \(B\) and, for every
parameter \(\lambda\), an algebra map \(q_\lambda\) from the centre \(Z\) of the complexified
archimedean enveloping algebra of \(G\) to \(B\), such that:

- for every map \(\xi\) from a topological space to the parameters whose real-linear
  observations are continuous, every \(z \in Z\) and every complex-linear observation
  \(L\) of \(B\), the function \(x \mapsto L(q_{\xi(x)}(z))\) is continuous;
- for \(\lambda \in \bigcap_i D_i\), each \(E_i(\lambda)\) is smooth, and whenever
  \(q_\lambda(z) = 1\) there is \(w \in Z\) such that \(z w\) acts as the identity on every
  smooth infinite slice of every \(E_i(\lambda)\).

## Proof

For each \(v_i\), the Library theorem `eisensteinCenterPolynomial`, instantiated with
`parabolicLeviCenterRestriction` and the Fréchet meromorphic continuation
`eisensteinMeromorphicContinuation`, gives a finite centre transfer \(Z \to Z_M\) into the
centre of the Levi enveloping algebra, a cofinite ideal \(J_i \subset Z_M\), and power
relations for each \(z\) whose constant coefficient is nonzero at \(\lambda\) when the
shifted image of \(z\) in \(Z_M/J_i\) is one. The algebra \(B\) is the finite product of the
quotients \(Z_M/J_i\), and \(q_\lambda\) is the product of the maps composing the transfer,
the centre shift by the differential of the parameter character of \(\lambda\), and the
quotient map.

The differential of the parameter character is complex linear in \(\lambda\)
(`adelicParameterCharacterDifferential`). So `continuous_centerShift_observation` makes the
observations of each factor continuous, and an observation of \(B\) is the finite sum of its
observations on the factors.

At a parameter in the common domain, smoothness comes from `eisensteinHolomorphyAutomorphy`.
If \(q_\lambda(z) = 1\), each factor of \(q_\lambda(z)\) is one, so each power relation has
nonzero constant coefficient at \(\lambda\). The algebraic lemma
`exists_mul_action_eq_self_of_finite_power_relations` then gives one \(w\) with \(z w\)
fixing all the continued series in the space of smooth rational functions. The finite slice
map intertwines the enveloping actions (`finitePlotSmoothSlice_envelopingAction`), which
gives the identity on each infinite slice.

## Sources

The transfer of the centre to the Levi with the \(\rho_P\) shift, and the cofinite ideal of
\(Z_M\) killing the slices of a \(K\)-finite automorphic form, are those of Mœglin and
Waldspurger, *Spectral decomposition and Eisenstein series* (1995), I.2.17, printed
pp. 37–38. The Library realizes them by `parabolicLeviCenterRestriction` and
`eisensteinCenterPolynomial`. Bernstein and Lapid, *On the meromorphic continuation of
Eisenstein series* (2024), §8.6, printed pp. 225–226, give the Fréchet-valued meromorphic
continuation used by `eisensteinMeromorphicContinuation`.

The finite product and the common right factor are derived constructions. They supply the
second member of the pair in an archimedean central-separation argument for the generic
vanishing step of Lapid's Proposition 5 (*On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, Clay Math. Proc. 13, 2011, §6, printed p. 323) and its
application on the Levi in §7, printed p. 324. Lapid's own proof of that step uses the
non-existence of invariant pairings between the induced representations.
