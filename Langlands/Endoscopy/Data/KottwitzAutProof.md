# Automorphisms of an elliptic endoscopic datum

`kottwitzAut` proves `KottwitzAutStatement`. For a standard elliptic
endoscopic datum in a reductive model with finite action, Kottwitz's three
conditions characterize membership in the automorphism group of the datum.
Here \(G\) is the ambient dual group `L.dual`, \(H\) is `D.dual`, \(E\) is
`D.group`, and \(Z=Z(G)\). We identify an element \(g\) of \(G\) with
\((g,1)\) in the ambient extension when conjugating elements of \(E\).
Write \(s\) for `D.s` and \(x_1,x_2\) for the projections of a lift \(x\).
Both directions use \(C_G(H)\subseteq H\), proved for standard data in a
reductive model by `StandardOutKernel.mem_dual_of_commute` in
`StandardOutKernelProof`.

The comparison is Kottwitz, *Stable trace formula: cuspidal tempered terms*
(1984), §§7.1–7.3, pp. 629–631. In (7.2.3) the equality in the subgroup
\(\mathfrak K(s,\rho)\) of §7.1 can be tested in the ambient component group.
`D.IsKottwitzAut` uses this equality and expresses preservation of the outer
action in (7.2.2) by comparing actions on \(H\) up to inner automorphisms.
`D.aut` uses the extension and central coset conditions of Kottwitz–Shelstad,
*Foundations of twisted endoscopy* (1999), §2.1, (2.1.5)–(2.1.6), pp. 18–19.
The proof compares the two predicates element by element.

## From the extension to Kottwitz's conditions

Since the twist is trivial, `D.s_mem` gives \(s\in G\). It commutes with
\(H\), so the centralizer inclusion gives \(s\in H\). It also gives
\(Z\subseteq H\). Let \(C\) denote `D.centerFixed`, the subgroup of \(Z(H)\)
whose elements commute with lifts in \(E\) modulo \(Z\). Each lift normalizes
the kernel \(G\) of the ambient extension and hence preserves \(Z\), giving
\(Z\subseteq C\). By the conjugation identity `D.conj` from the datum
(Kottwitz–Shelstad, (2.1.4a)),
\[
  x_1s x_1^{-1}s^{-1} = \operatorname{cocycle}(x_2)^{-1}\in Z
  \qquad (x\in E).
\]
Thus \(s\in C\).

For \(g\in D.\mathrm{aut}\), conjugation normalizes \(E\), hence also its
kernel \(H\), giving (7.2.1). For \(x\in E\) the product
\((gxg^{-1})x^{-1}\) lies in that kernel. Its first coordinate
\(y=gx_1g^{-1}x_1^{-1}\) satisfies \(gx_1g^{-1}=yx_1\), which gives (7.2.2).
Finally \(gsg^{-1}=zs\) for some \(z\in Z\), so the two elements belong to
\(C\) and already have equal cosets in \(C/(C\cap Z)\). This implies (7.2.3).

## From Kottwitz's conditions to the extension

For \(x\in E\), choose \(y\in H\) as in (7.2.2). The lifts
\(u=gxg^{-1}\) and \(b=(y,1)x\) induce the same conjugation on \(H\).
As they project to the same element of \(W\), \(b^{-1}u\) lies over \(1\)
with first coordinate in \(C_G(H)\subseteq H\). Thus \(b^{-1}u\in E\), and
\(b\in E\) gives \(u\in E\).

To prove normalization, suppose now that \(v=gxg^{-1}\in E\) for an
arbitrary pair \(x\). The inclusion just proved gives \(gvg^{-1}\in E\).
Hence \(g(xv^{-1})g^{-1}=v(gvg^{-1})^{-1}\) lies in \(E\) over \(1\).
By (7.2.1), conjugation by \(g\) reflects membership in \(H\), so
\(xv^{-1}\) lies in the kernel of \(E\to W\). Multiplying by \(v\) gives
\(x\in E\).

`EndoscopicDatum.discrete_centerQuotient` in `KottwitzCenter` uses the
reductive model, finite outer action and ellipticity hypotheses to give
discreteness of \(C/(C\cap Z)\). Each connected component is therefore a
singleton. By (7.2.3), \(s^{-1}gsg^{-1}\in Z\), so \(gsg^{-1}=zs\) for
some \(z\in Z\) as required in (7.3.1). This last step only needs
discreteness. The proof makes no assertion about the order of the
automorphism group modulo \(H\).
