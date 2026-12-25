# Integrating a full twisted orbit over its rational classes

`Langlands.Endoscopy.Tempered.rationalOrbital` proves
[`RationalOrbitalStatement`](RationalOrbitalStatement.md): with the
choices recorded in `RationalOrbitData`,
\[
 O^\theta_\delta(f) = \sum_i O^\sigma_{p_i}(f\circ e)
\]
for every Schwartz–Bruhat test \(f\) on \(G\). The notation follows the
statement: \(x\cdot_\theta y=x^{-1}y\theta(x)\) is twisted conjugation,
\(D\) is the twisted centralizer of \(\delta\) in \(G\), \(C_i\) is the
twisted centralizer of \(p_i\) in \(L\), \(c_i(z)=a_ie(z)a_i^{-1}\), and
\(D=\coprod_j b_{ij}c_i(C_i)\). The proof is a direct measure
calculation: lift the orbit function to \(G\), split \(G\) into translates
of \(e(L)\), and integrate piece by piece.

## Auxiliary lemmas

The file proves four private lemmas in the namespace `RationalOrbital`.

* `integral_eq_sum_translates`. Let \(e:X\to Y\) be a measurable embedding,
  \(\mu=\nu.\mathrm{comap}(e)\), and let finitely many measurable embeddings
  \(a_k:Y\to Y\) preserve \(\nu\) and satisfy: every \(y\) lies in
  \(a_k(e(X))\) for exactly one \(k\). Then for \(\nu\)-integrable \(f\),
  \(\int_Y f\,d\nu=\sum_k\int_X f(a_k(e(x)))\,d\mu(x)\). The sets
  \(a_k(e(X))\) are measurable, pairwise disjoint and cover \(Y\), so
  `integral_iUnion_fintype` splits the integral. On each piece,
  \(\nu\) restricted to \(a_k(e(X))\) is the image under \(a_k\) of
  \(\nu\) restricted to \(e(X)\), and that restriction is the image of
  \(\mu\) under \(e\) (`MeasurableEmbedding.map_comap`).
* `exists_compact_lift`. For a closed subgroup \(D\) with a right
  invariant measure \(\eta\) that is finite on compacts and positive on
  open sets, every continuous compactly supported \(\varphi\) on
  \(D\backslash G\) is the quotient average of a continuous compactly
  supported \(F\) on \(G\). Take \(F(x)=\varphi(Dx)\,\beta(x)\), where
  \(\beta\) is the compactly supported cutoff of
  `exists_compactNormalization_of_isMulRightInvariant`, whose
  \(D\)-average is \(1\) on the support of \(\varphi\).
* `mul_inv_mem_of_twistedConj_eq`. If \(x\cdot_\theta\delta=y\cdot_\theta\delta\)
  then \(xy^{-1}\in D\).
* `rational_partition`. Assume
  \((a_ie(x))\cdot_\theta\delta=e(x\cdot_\sigma p_i)\) for all \(i,x\).
  Then every \(y\in G\) can be written as \(b_{ij}a_ie(x)\) for exactly
  one pair \((i,j)\). For existence, take the unique \(i\) and some \(x\)
  with \(y\cdot_\theta\delta=e(x\cdot_\sigma p_i)\). Then
  \(y(a_ie(x))^{-1}\in D\); writing it as \(b_{ij}c_i(u)\) gives
  \(y=b_{ij}a_ie(ux)\). For uniqueness, if \(y=b_{kl}a_ke(z)\) then
  \(y\cdot_\theta\delta=e(z\cdot_\sigma p_k)\) because \(b_{kl}\in D\),
  so \(k=i\) by the class condition. Injectivity of \(e\) gives
  \(zx^{-1}\in C_i\), and then
  \(b_{il}c_i(zx^{-1})=y(a_ie(x))^{-1}\), so \(l=j\) by uniqueness of the
  coset. Thus
  \[
   G=\coprod_{i,j} b_{ij}a_i e(L).
  \]

## The main computation

1. **Topology.** \(D\) and \(C_i\) are closed, being defined by an
   equation between continuous maps. Each \(c_i\) is a closed embedding,
   since composed with the inclusion of \(D\) it is \(e\) on \(C_i\)
   followed by left and right translations. From
   \(a_i\cdot_\theta\delta=e(p_i)\) and \(\theta\circ e=e\circ\sigma\) one
   gets \((a_ie(x))\cdot_\theta\delta=e(x\cdot_\sigma p_i)\).
2. **Lift.** The orbit function \(\varphi(Dy)=f(y\cdot_\theta\delta)\) is
   \(f\) composed with the closed orbit embedding, so it is continuous with
   compact support. `exists_compact_lift`, applied to the centralizer
   measure of `Q`, gives \(F\) on \(G\), continuous with compact support,
   whose \(D\)-average is \(\varphi\).
3. **Smaller orbit functions.** For the class \(i\) put
   \(v_{ij}(x)=b_{ij}a_ie(x)\), a closed embedding of \(L\) into \(G\).
   The orbit function of \(f\circ e\) at \(p_i\) takes at \(C_ix\) the
   value \(\varphi(Da_ie(x))=\int_D F(d\,a_ie(x))\,d\eta(d)\). The
   centralizer measure of `P i` is the comap of \(\eta\) along \(c_i\),
   and left translations preserve \(\eta\) by the field `left` of
   `RationalOrbitData`, so
   `integral_eq_sum_translates` along \(c_i\) and the cosets
   \(b_{ij}c_i(C_i)\) rewrites this integral as
   \[
    \sum_j\int_{C_i}F(b_{ij}c_i(z)a_ie(x))\,dz
    =\sum_j\int_{C_i}F(v_{ij}(zx))\,dz .
   \]
   Hence this orbit function is \(\sum_j\) of the \(C_i\)-quotient
   averages of \(F\circ v_{ij}\).
4. **Quotient integrals.** Each \(F\circ v_{ij}\) is continuous with
   compact support, so the compatibility of the quotient measure of
   `P i` (its `averaging_integrable` and `integral_formula` fields)
   gives
   \[
    O^\sigma_{p_i}(f\circ e)=\sum_j\int_L F(b_{ij}a_ie(x))\,d\mu(x).
   \]
   Likewise the compatibility of `Q` gives
   \(O^\theta_\delta(f)=\int_G F\,d\nu\).
5. **Reassembly.** Left translations preserve the Haar measure \(\nu\)
   and are measurable embeddings, and \(\mu=\nu.\mathrm{comap}(e)\).
   Applying `integral_eq_sum_translates` to \(e\), the translations by
   \(b_{ij}a_i\) indexed by the pairs \((i,j)\), and the partition of
   `rational_partition` gives
   \[
    \int_G F\,d\nu=\sum_{(i,j)}\int_L F(b_{ij}a_ie(x))\,d\mu(x).
   \]
   `Fintype.sum_sigma` turns the sum over pairs into \(\sum_i\sum_j\),
   which is the sum of the terms in step 4.

The coset multiplicities that appear in `ComponentOrbitalStatement` do
not appear here: each pair \((i,j)\) contributes once to the partition of
\(G\) and once to the orbit function of class \(i\).
