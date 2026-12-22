# Coordinates from the represented centralizer

Let $x\in J(F)$ and suppose the full point centralizer is represented
by a connected reductive $H$. Let $P\to J$ and $D\to G$ be the derived
groups of connected reductive groups over a number field $F$. Fix
a representation $I\to P$ of the preimage of the centralizer and an
isomorphism $e:J_{\bar F}\to G_{\bar F}$. Write $y=e(x)$ and
$B=\bar F\otimes_F\mathbb A_F$.

`CentralizerChartStatement` asserts that there is a unique chart for
$I(B)$ whose embedding in $D(B)$ agrees in $G(B)$ with the image of
$I(B)$ under $I\to P\to J$ followed by $e$. In particular this realizes
the entire stabilizer of $y$ in $D(B)$, with the diagonal subgroup
preserved and reflected. Moreover, for each $\gamma\in G(\mathbb A_F)$
whose class over the geometric adeles equals that of $y$, there exists
$g\in D(B)$ carrying $\gamma$ to $y$.

This supplies the fixed embedding and nonemptiness in Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), §6.2,
pp. 381–382, in the case of simply connected derived groups. Then
$J=G_0$, $P=(G_0)_{\rm sc}$, $D=G_{\rm sc}$, $H=I_0$ and $I=I_1$.
The chart and transporter existence themselves use only the derived
inclusions. The Galois discrepancies of an inner twisting are a
separate condition.
