# Eliminating the endoscopic index in the rational sum

`DescentEliminationStatement` concerns the term `Family.X` in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.8.1(1)–8.2, pp. 917–918. Fix a representative $d$ and use the index set
of all endoscopic data relevant for $d$. `Expansion` from `DescentIdentity`
gives the target family for the simply connected centralizer. It may be
chosen separately for each auxiliary representative, to allow the change of
hyperspecial levels specified in VII.7.1, p. 872.

`Forget` describes the inputs to the fibre count of VII.5.1, p. 812. Its
surjection `q` forgets torus coordinates and has the Weyl orbits as fibres.
The stabilizer of an index maps onto the outer automorphism group of the
datum with kernel in bijection with the endoscopic Weyl group. Only the
bijection of the underlying sets is needed. The first conclusion is

$$
|q^{-1}(q(h))|\,|W^{\bar H}|\,|\operatorname{Out}(q(h))|=|W^{\bar G}|.
$$

`Expansion.Ordinary` supplies the ordinary coefficient comparison with
`kottwitzCoefficient` and the ambient Tamagawa number one for the listed
terms. The additional principal term, when present, has trivial outer
group and Tamagawa number one. The measure condition identifies the target
Tamagawa numbers with the numbers in `Family.X`.

Suppose the unipotent evaluation of each auxiliary transferred test equals
the evaluation of the corresponding transferred distribution on a common
test $f$. The second conclusion is $X[d,u]=|W^{\bar G}|A^E_{\mathrm{unip}}(f)$.
It uses `DescentIdentityStatement` to identify the sum with the recursive
parameter coefficient. Under the additional ordinary stabilization equality
at the identity this gives the invariant version at the end of VII.8.2.
The parametrization, exact sequence data, coefficient comparison, transfer
compatibility and ordinary stabilization are inputs, as appropriate to the
separate conclusions.
