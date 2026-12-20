# Proof of the group transfer equations

`principalRows` proves [the group comparison](PrincipalRows.md) at a common scale for the two endpoint rows. Write \(|t_n|\) for the nonzero Haar modulus `dilationRadius (t n)` viewed in \(\mathbb C\), and \(r\) for the common codimension specified by the two dimension identities. In `presented_sum` reindex the twisted sum by the injection in `ChartOrbit.Presents`. Terms off its image vanish. Pull each remaining integral back by the given measure-preserving equivalence. The inverse square dilation in the test cancels the square dilation of the orbit. The weight and test together supply \(|t_n|^{2d}\), while the Jacobian supplies \(|t_n|^{-2(d+r)}\). The sum therefore equals \(|t_n|^{-2r}a A_j(x)\).

Choose a threshold for the simultaneous row conditions. For each later scale and every index \(i\), choose the intermediate distribution
\[
 D_{n,i}=|t_n|^{-2r}a B_j=|t_n|^{-2r}b B'_k.
\]
Use zero at earlier scales. The first Lie matching equation now gives precisely the weighted sum needed by `twistedChartTransfer`. By the mass-one normalization, the compatible transfer factors and \(\delta>0\), that theorem gives twisted matching for \(U_{n,i}=mD_{n,i}\), where \(m=c\sqrt{\tau}/\sqrt{\delta}\).

For the ordinary side, wait until the chart and support conditions hold on the fixed test \(m y\). Apply `OrbitRow.groupValue_eq` to the chosen classes. The equality \(\dim Y=d'+r\) gives exactly the same power \(|t_n|^{-2r}\). Pull the scalar \(m\) out by linearity of the row, then use the second Lie matching equation and the equality of the intermediate distributions. This gives \(SO_i(\pi M_n(m y))=m D_{n,i}(z)=U_{n,i}(z)\). The threshold for the chart and support conditions may depend on the test, but the resulting equation holds for every \(i\) at once.
