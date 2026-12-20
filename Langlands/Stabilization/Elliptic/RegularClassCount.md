# Counting rational classes for a maximal torus

`RegularClassCountStatement` is the relative kernel calculation of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), (9.6.2)–(9.6.3), pp. 394–395, followed by the lemma on p. 395. The ambient group $G$ is connected reductive with simply connected derived group. For a maximal torus $T$ write

$$R=\ker[\ker^1(F,T)\to\ker^1(F,G)],\qquad
C=\operatorname{coker}[\ker^1(F,Z(\widehat G))\to\ker^1(F,\widehat T)].$$

The statement asserts finiteness and a bijection of $R$ with the complex character group of $C$, hence $|R|=|C|$. When $T$ is elliptic it also asserts

$$|R|/|\mathfrak K(T/F)|=\tau_1(G)/\tau_1(T).$$

`NumberFieldHasseKernel.Relative` uses actual cocycles and the torus inclusion. The dual map is `centreToTorusSha`, and both factors are `Coefficient.tauOne`. For the centralizer of a rational element the separate `AdelicFibreStatement` identifies the localization fibre with $R$.

The explicit global duality input is `TorusShaDualityStatement`, the functorial torus case of Kottwitz (1984), (3.4.5.1), p. 622. The reduction via the quotient by the derived subgroup is the trivial-fibre argument of Lemma 4.3.1, pp. 623–624. Its simply connected Hasse principle is `Langlands.GroupScheme.NumberFieldHassePrincipleStatement`, proved by `Langlands.GroupScheme.numberFieldHassePrinciple`. The comparison does not assume a duality for reductive groups.
