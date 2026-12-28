# Compact orders at a transporter

This module derives the local torus factor needed for the measure comparison of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146. Let \(i:H(F)\to G(F)\) be the map from the covering group and \(q\) a quotient with kernel the image of \(i\). Assume that all commutators lie in this kernel. Write \(T,S\) for the two stabilizers, with largest compact subgroups \(U,V\). At a transporter \(a\) the stabilizer condition reads

\[
h\in S \ \Longleftrightarrow\ a\,i(h)\,a^{-1}\in T.
\]

`StabilizerUnits.transported` is the ambient subgroup \(a^{-1}Ua\). Its image by \(q\) is \(q(U)\) since all commutators die in the quotient. Its preimage under \(i\) is the ambient image of \(V\). For the latter assertion `comap_transported` passes from the homomorphism on the stabilizers to the ambient groups. The requisite `comap_largest` uses the closedness of \(T\), continuity of \(i\) and the equality of the upper integral subgroup with the preimage of the lower one.

Suppose `PowerData` is given, the upper model is reductive and the integral center maps into \(U\). Let \(X,Y\) be tori with topological group identifications of their rational points with \(T,S\), respectively. Denote the central torus by \(Z\) and the lower integral subgroup by \(K\). Write \(c(B)\) for `LieSumData.compactOrder` of a torus \(B\). Then `PowerData.stabilizer_mass` proves

\[
 \operatorname{projectedMass}\big(q(K),q(U)\big)=
 \frac{c(Z)c(Y)}{c(X)}.
\]

Centrality keeps the integral center inside the transported subgroup. The compact product formula there expresses the left side as the order of a kernel divided by an image index. The positive subgroup formula computes this ratio. The embeddings of the two stabilizers preserve their positive indices, as does conjugation by \(a^{-1}\), and the central factor uses the maximality of the integral center.
