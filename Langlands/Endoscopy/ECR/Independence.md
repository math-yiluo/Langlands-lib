# Independence of the matching pair under ECR2

`Langlands.Endoscopy.ECR.independenceOfECR2` proves
`IndependenceOfECR2Statement` from [Relations](Relations.md). Fix a packet
for $P$, an element $s$ and endoscopic data $D$. In particular, both
pairs of connected tests use the same embedding `D.xi` and the same
packets for the two twisted parameters.

Suppose `ECR2Statement packet D` holds. Let $f$ satisfy `S.Support P s f`
and let $h$ and $k$ each match $f$ in the sense of `D.Matches`. Apply ECR2
first to $h$ and then to $k$, using the same support hypothesis each time.
Both products of normalized character sums equal `S.distribution P packet s f`.
Reversing the second equality and composing gives

$$
  D.\mathrm{value}(h) = D_\psi(s,f) = D.\mathrm{value}(k).
$$

This proves `IndependenceStatement D` without ECR1 or any assumption that
matching tests exist. The conclusion concerns the product for fixed data.

The independence assertion and (ECR2) appear together in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.6(2),
p. 22. Remark 1.6.1(2) explains the dependence of matching on the embedding.
The PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
