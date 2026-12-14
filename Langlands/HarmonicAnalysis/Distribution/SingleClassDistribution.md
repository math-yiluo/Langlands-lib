# Invariant distributions on a single closed conjugacy class

`OnConjugacyClass x D` means that $D$ is conjugation invariant and kills all Schwartz–Bruhat functions vanishing on the conjugacy class of $x$. These are algebraic distributions. The following consequences of finite-orbit spanning allow a distribution obtained by localization near a regular orbit to be compared with the orbital integral.

For a locally compact Hausdorff nonarchimedean group, if the class is closed and $D$ is nonzero then its support is the entire class. The support lies in the class by closedness and is nonempty since a distribution is supported on its own support. Pullback by inverse conjugation shows that the preimage of the support by each conjugation also supports $D$. Thus the support contains every conjugate of each of its points.

Under sigma-compactness, `OnConjugacyClass.exists_smul` specializes `finiteOrbitDistributionSpanning` to the conjugation action and the singleton family with representative $x$. The support calculation verifies the spanning hypothesis for $D$, so every other invariant distribution supported on the class is a scalar multiple of $D$.
