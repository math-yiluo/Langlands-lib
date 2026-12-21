# The rational centralizer in a toral chart

`LeadingSubsystemStatement` formulates the identification of the leading centralizer in a rational Lie chart. The sources for the application are Waldspurger, *Endoscopie et changement de caractéristique* (preprint), §5.3, p. 51, explanation of (2), and *Endoscopie et changement de caractéristique – intégrales orbitales pondérées*, §6.3, p. 1796, and §6.9, pp. 1805–06, passage to the stabilizer quotient in (13).

Fix a nonarchimedean local field $F$ with finite residue field $k$, a tame frame with grading, and coordinates `f` in a chart `C` for a root set $R$ of the based datum $D$. Assume that the Weyl order of the split pinning is invertible over the separable closure. A rational Lie element $z$ has coordinates $(Z_0,0)$ with vanishing roots exactly $S\subset R$. There is no depth assumption on $z$ in this calculation. In leading localization $S$ consists of the roots annihilated by the prescribed leading vector.

Take any closed immersion $j:H\to G$ representing the schematic centralizer of $z$. Such a presentation is provided by `Lie.elementCentralizerGroupι`. The statement has three conclusions.

* `C.Subsystem S j` gives connected reductivity of $H$, containment of the chart torus on geometric points over the separable closure and the precise image of $dj$ there. It consists of the toral subspace and the root spaces indexed by $S$.
* A rational vector $y$ has zero coordinates on all root lines outside $S$ if and only if $y=dj(b)$ for a unique rational Lie element $b$ of $H$.
* If $dj(b)$ has coordinates $(X_0,0)$ and $Z_0+X_0$ is regular on $R$, then the stabilizer in $G(F)$ of $z+dj(b)$ is the image of the stabilizer in $H(F)$ of $b$.

Indeed, after scalar extension and undoing the chart conjugation, the first calculation is the geometric toral centralizer calculation. The tangent centralizer is the kernel of $\operatorname{ad}(z)$, diagonal on the root spaces with eigenvalues given by the root evaluations on $Z_0$. Linear membership descends to $F$, and the closed immersion gives injectivity. For the last identification the stabilizer of the regular sum over the splitting field is the chart torus. It fixes $z$, hence rational stabilizer points come from $H(F)$. Equivariance and injectivity of the differential then reduce the stabilizer condition to fixing $b$.
