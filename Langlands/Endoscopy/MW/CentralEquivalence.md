# Central equivalences of twisted Levi extensions

`Langlands.Endoscopy.MW.CentralEquivalenceStatement` relates the central
quotient of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.3.3, pp. 60–61, to equivalences of the matrix
data. Use a `LeviCenterChart` and suppose the twist on the Weil-fixed
center agrees with the based action. The torus coordinates of the fixed
center then map onto the matrix fixed center, and the kernel of the
difference map maps onto the jointly fixed center.

Write \(A=Z(\widehat M)^\Gamma\), \(Z=Z(\widehat G)^\Gamma\) and
\(d(g)=g\widehat\theta(g)^{-1}\). The map `LeviTwist.parameterClass`
sends a central translation to its class in \(A/(Z\,d(A))\), the target
of `LeviTwist.comparison`.

Fix a smaller datum \(D\) and a starting element \(s\) in the twisted
Levi dual. Suppose two extensions \(E,F\) have respective parameters
\(xs,ys\), and each subgroup is the product of its connected dual
centralizer with the subgroup of \(D\). Their central translations have
the same parameter class exactly when some \(g\in A\) defines an
equivalence from \(E\) to \(F\). For each such \(g\in A\), the test is
\(gE.s g^{-1}=zF.s\) for some ambient central element \(z\). Equal classes
also give the same ellipticity condition. This classification concerns
equivalences arising from \(A\). It allows other equivalences of ambient
data, for example ones that move the Levi embedding.
