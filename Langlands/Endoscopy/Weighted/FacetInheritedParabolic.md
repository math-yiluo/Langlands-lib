# Parabolic descent with inherited root vectors

`Facet.InheritedParabolicStatement` formulates a version of Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, §§5.3–5.5, especially Lemma 5.4 on pp. 1791–1792. Here the
charts may use root vectors restricted from a larger root system, as in
`FacetInherited`. This permits successive restrictions along rational
Levis. The module states this version and proves its implication for
`Facet.ParabolicExpansionStatement`.

## The integral

Write \(M\subseteq L\subseteq G\) for the groups with root sets
\(S\subseteq T\subseteq R\). `Inherited.Parabolic` specifies \(Q=LU\)
in \(G\), identifying its roots \(q\) by the image of its geometric Lie
algebra. Both inclusions of \(M\) in \(G\) agree. Group embeddings and
their differentials are implicit below. With \(f\) the inflation of
\(\varphi\) at \((v,d)\), `Parabolic.integral` is

\[
 I_{Q,n}=
 \frac{\Delta_G(z)^{1/2}}{\operatorname{vol}_{db}(U(F)\cap nK_v n^{-1})}
 \int_{K_v}\int_{T_z(F)\backslash L(F)}\int_{U(F)}
 f(\operatorname{Ad}((a b n x)^{-1})z)
 v_M^Q(a b n x)\,\chi(H_Q(nx))\,db\,da\,dx .
\]

Here \(dx\) gives the special compact mass one. Its intersection with
\(L(F)\) has mass one for the Haar measure defining \(da\), and the
largest compact of the stabilizer \(T_z(F)\) has mass one in that
stabilizer. The radical measure \(db\) is arbitrary. `heightVector` uses
the inverse of evaluation on rational characters, in valuation units.
`eval_heightVector` recovers the original height by the inverse identity
for the linear equivalence, both here and for the direct normalization.
`vertices` takes the negatives of the \(M\)-parabolic heights for chambers
inside \(Q\), projected orthogonally to \(\mathfrak a_M^L\). Subtracting
one fixed projected vertex from the full list cancels the common
translation under left multiplication by the stabilizer in \(M(F)\).
`weight` measures the convex hull in this relative Euclidean space.
`test` descends the evaluation using the stabilizer identity.

## Common data

The two fields have common descent data, normalizing words, invariant
Euclidean frame, special position \(v_0\), root sets and residue field.
The rank bound and `WaldspurgerGood` are as in `FacetInherited`. Each
`At.Moves` gives a representative \(n\) in the special compact which
carries \(K_v\) to \(K_{v'}\) and carries the inflated test to the
inflation of the common test \(\psi\) at \((v',d)\). Both positions have
common residual actions and finite grades at depth \(d\).

For any common height function \(\chi\), the asserted expansion is

\[
 I_{Q,n}=cJ_M^G(z,f)+\sum_j c_j J_M^{L_j}(z,\operatorname{rea}(\varphi_j)).
\]

The roots of \(L_j\) lie between \(S\) and \(T\) and are strictly
contained in \(R\). When \(T\ne R\), \(c=0\). The form of the ambient
term for \(T=R\) uses the averaging formula of Lemma 5.5. The scalars,
root sets, transports, positions, depths and tests are common. When
\((v_0,0)\) and \((v',d)\) are admissible, the correction pairs must be
admissible for their restricted transports. Each local `Parabolic.Expands`
fixes all lower charts with their special bases before varying the regular
toral element and the indicated stabilizer inclusions and measures. It
requires the corresponding inclusions and orbit measures to exist for
the summands.

For charts normalized directly by their own words,
`Realization.Parabolic.inherited` keeps the integral data unchanged.
`At.Moves.inherited` retains the two transport identities and compact
membership. Forgetting the extra information on each lower base converts
the two expansions into the direct ones. This proves
`parabolicExpansion_of_inherited`.
