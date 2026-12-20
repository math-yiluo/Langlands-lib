# Lifting the prime-to-residue-characteristic point of a diagram

`Langlands.Endoscopy.Weighted.DiagramTorsionLiftStatement` isolates the
torus calculation in the construction of an unramified diagram. Write
\(K=F^{\mathrm{sep}}\) for a characteristic-zero nonarchimedean local
field \(F\) with residue characteristic \(p\). `DiagramTorsion p` means
that some positive integer prime to \(p\) kills the point.

Let \(T,H\) be tori over \(F\), with a reductive integral model \(M\)
of \(T\). Let \(\theta\) be an \(F\)-automorphism of \(T\) and let
\(\pi:T\to H\) be an \(F\)-homomorphism inducing a surjection on
\(K\)-points with kernel \((1-\theta)T(K)\).
Suppose a locally constant cocycle \(z\) in \(T(K)\) is trivial on
inertia and takes prime-to-\(p\) torsion values. If \(b\in H(K)\) is
prime-to-\(p\) torsion and \(\sigma b=\pi(z_\sigma)b\) for all
\(\sigma\in\operatorname{Gal}(K/F)\), there exists prime-to-\(p\)
torsion \(\rho\in T(K)\) in `unramifiedUnit M` with
\[
  \pi(\rho)=b,\qquad \sigma\rho=z_\sigma\rho
  \quad\text{for all }\sigma\in\operatorname{Gal}(K/F).
\]

Waldspurger's 2006 manuscript on twisted endoscopy and orbital
integrals, §5.9(ii), pp. 69–70, uses the two tori \(T_0,T^\flat\) after the
conjugations by \(g_0,h\). The map is (2) on p. 70 and \(b\) is the
point corresponding to \(\epsilon\) on \(T^\flat\). A lift can be
corrected in the kernel by solving the Frobenius equation there.
The corrected point is the toral factor of \(\eta=\rho\theta^*\).
Waldspurger's weighted twisted fundamental lemma, §5.4, pp. 151–152,
cites the diagram construction as [9], Lemma 5.7(ii). The statement
here starts with the quotient map over \(F\) and concerns this lifting
step alone.
