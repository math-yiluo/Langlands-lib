# Independence after enlarging the set of places

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.5.4, printed p. 1213, use a finite enlargement of places that separates a
finite family of irreducible characters. `AdelicLevelIndependenceStatement`
formulates this separation on the full adelic tests with the unit at the
omitted places, before passage to local invariant quotients.

Fix a finite family of `AdelicOmegaRep` for one `AdelicTwist`, with dense
simple and pairwise nonisomorphic ordinary test modules. Use compact open
subgroups \(L_p\) of the local groups at finite places as in `AdelicUnitTest`.
Every adelic point has component in \(L_p\) at almost every finite place,
and the subgroup of points trivial at infinity and in \(L_p\) at all finite
places is compact. Then there is a finite set \(V_0\) of finite places such
that for every \(V\supseteq V_0\) the following implication holds. If
\[
   \sum_i b_i\operatorname{tr}_{M_i}((T_{i,h}U_i)|_{M_i})=0
\]
for every compact-finite adelic test of the form
\[
   h(g)=f_V(g_\infty,(g_p)_{p\in V})
        \mathbf 1_{\{g_p\in L_p\ \forall p\notin V\}},
\]
then \(b_i=0\) for every \(i\). In particular \(V\) may also contain any
prescribed finite set of ramified places. The displayed factor may depend
jointly on all displayed coordinates.

As in `AdelicCharacter`, the coordinate is \(g\mapsto g\delta\),
\(U_i=\widetilde\rho_i(\delta)\) with the covariance of X.5.1, printed
p. 1204, and \(T_{i,h}\) uses full left Haar measure. At the omitted places
the test convention is the unscaled subgroup indicator. The conclusion
concerns the global characters of the given finite family. The multiplier
argument separating infinitesimal characters in an infinite sum is distinct.
