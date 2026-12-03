# Galois-compatible Moy–Prasad isomorphisms for root blocks

`unramifiedRootBlockGalois` proves `UnramifiedRootBlockGaloisStatement` at arbitrary
universe `u`. Let \(F\) be a nonarchimedean local field, \(K=F^{\mathrm{ur}}\),
\(\mathcal O\) the valuation ring of \(K\), and \(G\) an affine group over \(F\).
Fix the apartment lift \(L\) and let \(x=L.e(y)\) be the lift of the apartment point
\(y\). For \(0<r\le s\le 2r\), take smooth affine \(\mathcal O\)-models \(M_r\)
and \(M_s\) of \(G_K\) with \(M_r(\mathcal O)=G(K)_{x,r}\) and
\(M_s(\mathcal O)=G(K)_{x,s}\). Here \(G(K)_{x,t}\) denotes the full minimal
congruent Moy–Prasad subgroup of the lifted building data at \(x\) and depth \(t\).
Identify \(\operatorname{Lie}(M_t)\) with its image lattice in
\(\operatorname{Lie}(G_K)\).

For an indivisible relative root \(a\) of the lifted building data, write
\(Q_{a,t}=U_{a,x,t}U_{2a,x,t}\) and
\(\Lambda_{a,t}=\operatorname{Lie}(M_t)\cap(\mathfrak g_a+\mathfrak g_{2a})\).
The theorem gives a surjective homomorphism \(Q_{a,r}\to\Lambda_{a,r}/\Lambda_{a,s}\)
with kernel \(Q_{a,s}\), compatible with coefficient conjugation on the group and
on the Lie algebra. The doubled-root factor is the trivial subgroup when \(2a\)
is absent.

## Block models and their Lie lattices

For each indivisible root, `rootSubgroupRealization` supplies a closed representative
\(j_a\colon U_a\to G_K\) with Lie image the positive weight span of \(a\). At each depth
\(t\), `exists_rootBlockModel` supplies a smooth integral model \(N_{a,t}\) of \(U_a\).
Its point image under \(j_a\) is the block set and its first congruence point image is
the block set at \(t+1\). The first equality identifies the subgroup closure in
`rootBlockSubgroup` with the block set itself.

At each of the two depths, `lieLattice_eq_minimalCongruentTorusLie_sup_iSup` uses
the smoothness of \(M_t\) and the equality \(M_t(\mathcal O)=G(K)_{x,t}\) to
write \(\operatorname{Lie}(M_t)\) as the sum of the minimal congruent torus lattice
and the images \(d j_a(\operatorname{Lie}(N_{a,t}))\). The torus term has weight
zero. Distinct indivisible roots have disjoint positive rays of characters, so
`inf_rootLieSpace_eq_of_iSup` identifies \(\Lambda_{a,t}\) with the image of the
single block model. `exists_blockVectorLie_of_models` then identifies membership in
that image with having the form \(\theta_a(z)+\theta_{2a}(w)\), where
\(z\in U_{a,x,t}\) and \(w\in U_{2a,x,t}\). It supplies the same coordinates at both
depths. The first coordinate is the point-to-Lie map on the vector group
\(U_a/U_{2a}\). The second uses the vector group of weight \(2a\).

## The quotient and its Galois action

The central-product lemma sends a factorization \(zw\) to the class of
\(\theta_a(z)+\theta_{2a}(w)\). The doubled root group centralizes the first factor,
and the two tangent coordinates have disjoint weights. The kernel of the first
coordinate is the doubled root group. In that group the valuation at \(2a\) doubles
the valuation at \(a\), so \(U_{a,x,r}\cap U_{2a}(K)\) belongs to the doubled-root
factor at depth \(s\). This is where the proof uses \(s\le 2r\). The central-product
lemma gives the representative formula, surjectivity, and the depth-\(s\) kernel.

The action on characters preserves the actual roots and their indivisibility. The
identity `L.fixed` carries each depth group to its counterpart under the conjugate
root. On the first coordinate, uniqueness for the infinitesimal torus commutator modulo
the doubled root identifies the conjugate tangent with the tangent of the conjugate
point. For the doubled-root coordinate the commutator has trivial modulus. Together
these identities carry the point-coordinate sum \(Y\) of any factorization to the
coordinate sum of the conjugate factorization.

For an arbitrary representative \(X\) of the same Lie class, the quotient relation gives
\(-Y+X\in\Lambda_{a,s}\). The depth-\(s\) coordinate description transports this difference
into \(\Lambda_{\sigma a,s}\). Since the depth-\(s\) lattice is contained in the depth-\(r\)
lattice, the conjugate of \(X\) lies in \(\Lambda_{\sigma a,r}\) and represents the class
of the conjugate coordinate sum. This proves the claimed equality for every representative.

The root-group point-to-Lie comparison and the valuation and tangent descriptions correspond
to Kaletha–Prasad, *Bruhat–Tits Theory*, A.5.19, C.5.1, and §C.4. The equivariant
root-block comparison is used in the proof of Theorem 13.5.1(1).
