# Telescoping the elementary gamma terms

`segmentZeta` proves `SegmentZetaStatement`, the telescoping step in AGIKMS §7.3, pp. 126–127. Put $R=\sqrt q$, $T=\exp(-s\log q)$ and $E_i=1-zR^{-(a+2i+1-d)}T$. Each length-one term is $E_i/E_{i+1}$. The proof inducts on the number $j$ of terms to get $E_0/E_j$ near zero off the origin. At the initial step it uses nonvanishing of $E_0$, and at each subsequent step nonvanishing of $E_j$. These follow from `euler_eventually_ne`.

At $j=d$, $E_0=1-zT R^{d-1}/R^a$ and $E_d=1-zR^{-a}T/R^{d+1}$. The length-$d$ term has the same denominator $E_d$. After cancellation, its inverted monomial contributes $(-R^a/(RzT))^{d-1}$. The remaining Euler factors give precisely the ratio in `rawZetaTerm`. `blockTerm_ne` proves nonvanishing of the comparison term on a punctured neighborhood using both its Euler factors and the nonzero monomial. Nothing in the proof requires evaluating a quotient at a zero of an Euler factor.
