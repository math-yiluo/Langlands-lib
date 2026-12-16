# Extending homomorphisms from torsion in twisted coinvariants

`Langlands.GroupTheory.coinvariantExtension` proves
[`CoinvariantExtensionStatement`](TwistCoinvariants.md). Let \(c:P\to B\)
be the given equivariant surjection of abelian groups. Write
\(\delta(h)=h(\sigma h)^{-1}\) and define \(\delta_B\) similarly.

## Comparing the coinvariants

The composite \(P\xrightarrow{c} B\to B_{\sigma_B}\) is surjective.
The lemma `twistChange_range_eq_ker` identifies its kernel with
\(\operatorname{im}\delta\). Indeed, equivariance gives
\(c(\delta(h))=\delta_B(c(h))\), so every change of twist lies in the kernel.
Conversely, suppose \(c(x)=\delta_B(b)\). Choose \(h\) with \(c(h)=b\).
Then \(x/\delta(h)\) belongs to \(\ker c\), so Lang surjectivity on
\(\ker c\) gives \(k\) there with \(\delta(k)=x/\delta(h)\).
Since \(\delta\) is a homomorphism, \(\delta(kh)=x\).

Now `QuotientGroup.liftEquiv` gives an isomorphism
\(P_\sigma\to B_{\sigma_B}\) sending \([h]\) to \([c(h)]\).
The quotient of the finitely generated group \(B\) is finitely generated,
and `Group.fg_of_surjective` transfers this property along the inverse
isomorphism to \(G=P_\sigma\).

## Retracting onto torsion

For a finitely generated abelian group \(G\), `fg_torsion_retraction`
uses `CommGroup.equiv_free_prod_prod_multiplicative_zmod` to choose an
isomorphism \(e:G\to X\times F\). The group \(X\) is a finite power of
\(\mathbb Z\) written multiplicatively, hence torsion-free. The group
\(F\) is a finite product of cyclic groups of orders \(p_i^{n_i}\),
finite because each prime power is nonzero.

Write \(T\) for the torsion subgroup of \(G\). In `torsion_retraction_of_prod`,
the map \(y\mapsto e^{-1}(1,y)\) takes values in \(T\) since \(F\) is finite.
Call this homomorphism \(j:F\to T\) and let \(p:G\to F\) be the second
coordinate of \(e\). For \(a\in T\), the first coordinate of \(e(a)\) has
finite order in \(X\), so it equals \(1\). Thus \(j(p(a))=a\). This proves
both that \(j\) is surjective, hence \(T\) is finite, and that
\(r=j\circ p\) retracts \(G\) onto \(T\).

Given any homomorphism \(\kappa:T\to D\) to an abelian group, take
\(\chi=\kappa\circ r\). This agrees with \(\kappa\) on \(T\), and its
image lies in the finite image of \(\kappa\). The positive integer
\(N=|T|\) works simultaneously for every \(x\in G\). Indeed,
\(\chi(x)^N=\kappa(r(x)^N)=\kappa(1)=1\) by `pow_card_eq_one'`.
Pointwise equality gives \(\chi^N=1\) in the homomorphism group.
