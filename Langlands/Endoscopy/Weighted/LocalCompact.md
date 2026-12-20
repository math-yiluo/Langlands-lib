# Compact normalization for a pair of local stable Lie families

`LocalCompactStatement` expresses the effect of changing the centralizer
measures in the stable identity for a nonstandard Levi pair. It is a
consequence of the quotient convention in Halleck-Dubé, Definition 16.1,
the matching of measures in Remark 17.7, and the positive subgroup
normalization in Waldspurger, *Endoscopie et changement de
caractéristique*, §§2.2–2.3 and §3.1.1, formula (1).

Consider two `StableLieFamily` values with real frames related by
`realPush`. Fix regular parameters \(b,c\), centralizer charts with tori
\(T,U\) and measures \(dt,du\). Assume `GoodPrime` for the residue
characteristic, `PairedHaar` for the measures in these charts, and
`Uses` for each family. The last two conditions on measures are
available from the witnesses of `PairedAt`. The formula does not need
the other conditions in `PairedAt` on the toral representatives.

At all rows of each stable sum there is a unique family of compatible
stabilizer and quotient measures assigning mass one to the largest
compact subgroup of each stabilizer. Write \(S_T^1,S_U^1\) for the
resulting stable values at the full rows. Put
\[
  a=[K_T:T^+],\qquad d=[K_U:U^+],
\]
where \(K\) is the common norm kernel of the rational characters and
the superscript \(+\) denotes the positive subgroup. Then for every
\(C\in\mathbb C\),
\[
  L.\mathrm{stable}(b)=C\,N.\mathrm{stable}(c)
  \quad\Longleftrightarrow\quad
  S_T^1=C\,\frac{a}{d}\,S_U^1 .
\]
This is a change of normalization within one field. It leaves the
comparison of the normalized stable values as a separate question.
