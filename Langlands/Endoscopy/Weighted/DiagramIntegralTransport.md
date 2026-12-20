# Integral conjugation between maximal tori

In the unramified diagram used in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, pp. 151–152, one must carry the
torus containing the endoscopic torsion point to the reference torus.
The proof of §5.9(ii) of the manuscript of [9], pp. 69–70, uses a
conjugator \(h\) in the unramified hyperspecial subgroup of the simply
connected derived cover. The change of data in §5.2 of the 2009 paper,
p. 150, also uses integral Weyl representatives.

`DiagramIntegralTransportStatement` gives a common formulation of these
two requirements. Let \(H\) have a reductive integral model \(M\) over a
nonarchimedean local field \(F\) of characteristic zero. Write \(j\) for
the map to \(H\) from its simply connected derived cover \(C\).
There exists a reductive model \(L\) of \(C\) extending this map to \(M\)
and cutting out the preimage of the integral points over both \(F\) and
\(F^{\rm nr}\). In the geometric point group the second equality reads
\[
 L(\mathcal O_{F^{\rm nr}})
   = j^{-1}\big(M(\mathcal O_{F^{\rm nr}})\big)\cap C(F^{\rm nr}).
\]
The intersection keeps track of the field of definition of the lift.

For any two maximal \(F\)-tori admitting reductive models mapping to
\(M\), let \(U,V\) be the images of their geometric points in
\(H(F^{\rm sep})\). Some \(h\in L(\mathcal O_{F^{\rm nr}})\) satisfies
\(j(h)Uj(h)^{-1}=V\). Moreover, given any geometric conjugator \(x\)
from \(U\) to \(V\), one can choose \(h\) so that the conjugations by
\(j(h)\) and \(x\) agree on all of \(U\). Taking the same torus twice
gives the assertion for a prescribed Weyl action.
