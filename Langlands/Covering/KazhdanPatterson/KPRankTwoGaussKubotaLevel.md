# Kubota splittings for the rank-two Gauss sum series

The construction realizes the principal congruence splittings used in the
rank-two calculation of §II.3. It starts with a rank-two adelic cover datum
at \(c=0\). At each finite place, `finitePlaceOpenSplitting` chooses a splitting
over an open subgroup of \(\mathrm{GL}_2(K_v)\) whose induced topology agrees
with the one on the local cover.
[Kazhdan–Patterson, *Metaplectic forms*, §II.3, printed p. 128.](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

For a sufficiently deep principal congruence subgroup, restrict the open
splitting to that subgroup. For either root, a small parameter \(x\) gives a
transvection with parameter \(x/n\) in the domain of the open splitting. Its
lift has the same \(n\)-th power as the specified root lift at \(x/n\), since
the kernel is central and killed by \(n\). This gives agreement at \(x\).
For a coordinate diagonal with entry \(1+x\), the local power-map property
gives an \(n\)-th root and implies agreement of the open splitting with the
coordinate lift near \(1\). The inverse entry is integral there, so its
deviation from \(1\) also belongs to the level ideal. The power identity for
coordinate lifts then gives the diagonal clause for every choice of roots
and lifts.

`exists_kpRankTwoGaussKubotaLevel` combines these local bounds with the Gauss
argument condition. Given the tame places away from \(S\), an admissible
additive character, an \(S\)-integer argument, and root and Weyl lifts with
the specified projections, it constructs positive exponents dominating
the prescribed depths. The local ideals extend the global product of prime
ideal powers, and the splittings satisfy `IsKPRankTwoKubotaLevel`.
