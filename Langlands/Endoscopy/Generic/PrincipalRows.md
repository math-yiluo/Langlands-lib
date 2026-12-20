# Two group transfers through a common space of Lie algebra tests

`PrincipalRowsStatement` gives a geometric criterion for the two group matching equations in `PrincipalDescentStatement`. The scalar and comparison of dilations are motivated by Varma, *On descent and the generic packet conjecture*, Proposition 6.8 and Remark 6.10, pp. 146–147. The sufficient conditions on individual orbital rows are derived here. They concern the singleton argument for Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix D.1.

Take the twisted tensor push, measures, continuous maps, mass-one test, normalized transfer datum \(T\), chart \(e\) at zero and compatible chart orbits of `TwistedChartTransferStatement`, with \(\delta>0\). Use a common sequence of nonzero scalars \(t_n\to0\). Let the endpoint spaces \(X,Y\) over the same nonarchimedean local field have dimensions \(d+r,d'+r\). Let \((A,B)\) and \((B',C)\) be pairs of weighted orbital rows on \((X,Z)\) and \((Z,Y)\), respectively. Each pair defines `LieMatches` by equality of all its row values. Assume that for each test on \(Y\), the ordinary group tests \(M_n\) eventually represent its regular dilation of degree \(d'\) through a chart \(e'\), and eventually have support in each prescribed neighborhood of the identity. Fix a linear operator \(\pi\) on ordinary group tests and ordinary group distributions \(SO_i\).

Assume there is one ordinary identity neighborhood \(W\) with the following properties for all sufficiently large \(n\) and all stable indices \(i\). One may select row indices \(j,k\), scalars \(a,b\), and ordinary group classes for the terms of \(C_k\), depending on \(n,i\).

* `ChartOrbit.Presents` pairs the terms of \(A_j\) injectively with the rational representatives at \(i\). All remaining representatives have empty chart orbit. Each paired orbit agrees with the Lie orbit after dilation by \(t_n^2\) under a measure-preserving measurable equivalence of quotient spaces. Its weight \(\kappa\) is the term weight times \(a|t_n|^d\).
* The distributions \(aB_j\) and \(bB'_k\) coincide on \(Z\).
* The ordinary classes satisfy `InChartAt` at \(t_n,d'\), including the weight relation. On tests supported in \(W\), \(SO_i\circ\pi\) is \(b\) times their weighted group integral.

Put \(m=c\sqrt{\tau}/\sqrt{\delta}\). Then a single family of distributions \(U_{n,i}\) on \(Z\) works in both equations. For each matching \((x,z)\), the tensor lift of the regular dilation of \(x\) eventually matches \(z\) under \(T\) with forms \(U_{n,i}\). For each matching \((z,y)\), eventually for every \(i\),
\[
 SO_i(\pi M_n(m y))=U_{n,i}(z).
\]
This criterion leaves the geometric identifications, the comparison of weights and the existence of Lie matches as separate problems.
