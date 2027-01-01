# The paired action with a grouped GL model

`GroupedActionStatement` is a conditional form of the extension calculation motivated by AGIKMS, arXiv:2410.13504v3, §1.7 p. 24, §1.10 pp. 29–30, Lemma 6.3.1 pp. 106–107, and §D.2 pp. 181–182. It isolates the passage from a supported product identity to an actual intertwiner, for use when a GL factor may itself have several irreducible parameter summands.

Assume the grouped parameter data, tensor catalogue, packet coordinates, matrix presentations and ambient temperedness of `GroupedComponentStatement`. The residual key $y$ is tempered with zero Arthur element, and its standard degree and every original GL width are strictly smaller than the ambient degree.

Use `CoTempered.PairedExtension.Model` on $X\times G_y$ with an irreducible admissible class on $X$. Here $X$ can stand for the whole GL product. The model supplies the parabolic, lift and operators for every full residual class. Its lift must act by $\theta$ on $X$ and conjugation by $\varepsilon$ on the residual group. For a nonempty packet these operators already give existence of a GL extension. The assertion is uniform in the first factor and does not identify its class from the parameter multisets.

Fix such an extension $U$ and a residual representative $s$. Assume ECR2 for tempered keys on the strictly smaller residual group, `ReferenceComponents` for the packet and equality of pairings at repeated labels. Write $\Phi$ for the twisted distribution of $U$ and $L(f,h)$ for the model trace with the residual test translated on the left by $\varepsilon^{-1}$. This trace includes the packet weights and reciprocal component index. Take one test $f_0$ with $\Phi(f_0)\ne0$. For every supported $h$ require a matching finite sum of tensors with
$$L(f_0,h)=\Phi(f_0)\sum_j \mathrm{value}(k_j).$$
For sizes other than one require the corresponding tensor relation. On an even orthogonal residual group also require either vanishing of $L(f_0,-)$ on the opposite component or the following finite order conditions. The shift squares to one, $\theta$ has a positive period, $U$ fixes a nonzero functional, and each actual extension has some positive power equal to one.

Then $L(f,h)$ is $\Phi(f)$ times the residual distribution at $s$ on **all** product tests. At each occurrence $k$ the action equals
$$\langle s,k\rangle\, U\otimes\pi_k(\varepsilon).$$
`Model.ActsBy` gives this equality on the inducing space, on sections of the translated induction and after the normalized operator. Finally assume `SignedResidualGeneric` for a residual character and a Levi character restricting to that character on the residual subgroup. If $U$ fixes every first-factor functional transforming as prescribed by the Levi character on elements with residual coordinate one, the paired extension fixes every Levi Whittaker functional. These conclusions do not construct the matching tests, the normalized GL model or the residual generic packet.
