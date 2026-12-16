# Discriminant and mass normalizations on the formal disc

`Langlands.Ngo.DiscriminantNormalizationStatement` isolates the local calculation in Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS 111 (2010), §§1.10.3 and 1.11.1–3, pp. 21–22. The common-volume equivalence records the cancellation in the application of Proposition 8.2.5 (p. 144) to the local identity.

Let $k$ be a finite field of size $q$. In $k[[X]]$ take local equations $g,h,r$ for the pullbacks of the ambient discriminant, the endoscopic discriminant and the resultant divisor, respectively. The hypothesis `Associated g (h * r ^ 2)` expresses $g=h r^2$ up to a unit. This is the local equation form of $\nu^*D_G=D_H+2R_H^G$ after pullback to the disc. The statement applies to any three such series and assumes $g\ne 0$, corresponding to regular semisimplicity at the generic point.

It asserts that $h$ and $r$ are also nonzero and that their orders satisfy $d_G=d_H+2e$, where $d_G=\operatorname{ord}_X(g)$, $d_H=\operatorname{ord}_X(h)$ and $e=\operatorname{ord}_X(r)$. Thus the use of `toNat` on the extended orders involves only finite values. The real function `discriminantFactor q d` is $(\sqrt q)^{-d}$, with positive square root for the residue cardinality. Writing $\Delta_G,\Delta_H$ for its values at $d_G,d_H$, the ratio $\Delta_H/\Delta_G$ equals $q^e$.

For arbitrary complex values $O^\kappa$ and $SO$, each of the following equations is equivalent to $O^\kappa=q^e SO$.

* $\Delta_G O^\kappa=\Delta_H SO$.
* $V O^\kappa=q^e(V SO)$ for a common real volume $V>0$, with the equivalence holding for each such $V$.

This is a derived normalization statement. Its application needs the geometric divisor identity, the orbital values and the identification of both masses with the indicated products for the same centralizer measure. Those results are separate from this calculation.
