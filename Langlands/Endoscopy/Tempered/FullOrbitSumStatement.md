# Weighted full and connected orbital sums

`FullOrbitSumStatement` compares a full orbital sum with connected
product orbital sums. This finite multiplicity calculation is derived
for the full character identity of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, §1.10 p. 30,
the product calculation of Lemma 6.3.1 pp. 106–107 and the separate
indices in §1.6 pp. 22–23 and Remark D.2.2 p. 182. The hypotheses
specify the geometry and the weight comparison needed for this use.

`FullOrbitForm` on \(G\) has a finite index set \(R\), points
\(\delta_r\), weights \(d_r\) and compatible centralizer and quotient
measures for the twist \(\theta\) and Haar measure \(\nu\). Its value is
\[
 D(f)=\sum_r d_r O^\theta_{\delta_r}(f).
\]
Let \(O\) be a `LeviOrbitFamily` on \(L=\prod_i H_i\), with twists
\(\sigma_i\) and measures \(\mu_i\). Fix a finite list of tuples of
stable parameters \(\gamma_l\), indexed by \(l\in K\), with complex
weights \(w_l\). Repetitions are allowed. `orbitAverage` is the linear
functional \(v\mapsto\sum_l w_l v(\gamma_l)\), with no further division.

`RationalProductCover` specifies a closed embedding \(e:L\to G\)
intertwining the continuous product and full twists, with product
measure the comap of \(\nu\). For a positive integer \(n\), assign
each `Rows` entry \((l,(s_i)_i)\), with \(s_i\) a rational index at
\(\gamma_{l,i}\), to some \((r,j)\in R\times\mathrm{Fin}(n)\).
Require the equality
\[
 d_r = w_l\prod_i O.\mathrm{weight}_i(\gamma_{l,i},s_i).
\]
Over **each** \((r,j)\), require `RationalOrbitData` for the full
point \(\delta_r\) and the product points in that fiber, with their
specified tuple measures. This includes the closed orbit embedding,
unique coverage by the smaller classes and the centralizer measure
comparison. Thus \(n\) counts complete decompositions of a full class.

The theorem gives a distribution \(A\) on \(G\) with \(A(f)=D(f)\).
Its value depends only on the restriction to \(e(L)\). If the
Schwartz–Bruhat test \(h\) on \(L\) satisfies \(h=f\circ e\), then
\[
 n A(f)=\sum_l w_l\, O.\mathrm{productSum}(\gamma_l,h).
\]
The integer \(n\) is part of the geometric data. Identifying it with
an index in a particular transfer requires a construction of the
assignment and its fibers.
