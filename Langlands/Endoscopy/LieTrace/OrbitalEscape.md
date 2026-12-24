# Uniform escape for bounded families of Lie orbital integrals

Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques*, IV.1, pp. 54–55, bounds a family of orbits by a compact set of
representatives. The restriction on possible directions at infinity in IV.4,
pp. 57–58, motivates the following unweighted separation lemma.

Let \(F\) be a nonarchimedean local field, \(G\) an affine group scheme locally
of finite type over it, and \(P\) a `LieKernel.Kernel` for \(G\). Call \(z\) a
`NullDirection` if every continuous \(F\)-valued function on the Lie algebra
invariant under \(G(F)\) takes the same value at \(z\) and at zero. This definition
does not assert any algebraic description of these directions.

Suppose the rational orbits of all \(y\in C\) meet a common compact set and
\(z\) is not a null direction. For each compact set \(B\), `OrbitalEscapeStatement`
gives neighborhoods \(U\) of \(z\) and \(A\) of zero in the Lie algebra and in
\(F\), respectively. Whenever \(a\in A\) and \(ax\in U\), every Schwartz–Bruhat
test supported in \(x+B\) satisfies \(P.J(y,f)=0\) for every \(y\in C\).
Here `P.J` uses the chosen orbital measures and discriminant factor on regular
points and is defined as zero on other points. This vanishing uses only the
orbital integrals, independently of any Fourier expansion.
