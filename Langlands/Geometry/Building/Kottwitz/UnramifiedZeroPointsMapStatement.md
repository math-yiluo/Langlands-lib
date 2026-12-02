# Functoriality of the zero subgroups over \(K\)

`Langlands.Geometry.Building.UnramifiedZeroPointsMapStatement` asserts
that a homomorphism \(f:G\to H\) over the maximal unramified extension
\(K=F^{\mathrm{ur}}\) of a nonarchimedean local field \(F\) maps
\(G(K)^0\) into \(H(K)^0\). The subgroups are
`UnramifiedZeroDatum.zeroPoints` for arbitrary supplied data for \(G\)
and \(H\). Each datum contains a simply connected derived cover and
hence supplies connected reductivity of its group.

The assertion follows mathematically from the equality of \(G(K)^0\)
with the kernel of the Kottwitz homomorphism and functoriality of that
homomorphism. These are the unramified part of Proposition 11.5.4 and
the functoriality in Lemma 11.5.1 of Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), printed pp. 430–431 (PDF pp. 461–462).
The defining data for \(G(K)^0\) are those of Definition 2.6.23(1).
