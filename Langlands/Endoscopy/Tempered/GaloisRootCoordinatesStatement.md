# Rational and geometric root coordinates

`GaloisRootCoordinatesStatement` supplies a descent fact for the root-space
comparison in the proof of AGIKMS, Lemma D.3.1, p. 187. In particular it
allows changes of individual geometric coordinates that respect the Galois
action to be realized over the ground field.

For any Galois extension $K/F$, take a finite Galois root set $R$ and a
finite-dimensional $F$-space $V$. Suppose the $F$-linear maps
$P_\alpha:V\to K$ separate vectors and satisfy
$P_{\sigma\alpha}(v)=\sigma P_\alpha(v)$ for $\alpha\in R$. Then
$\dim_F V\leq |R|$. In case of equality the geometric span of the tuples
$(P_\alpha(v))_{\alpha\in R}$ is all of $K^R$. Every function on the ambient
additive group whose restriction to $R$ is Galois equivariant agrees on $R$
with the coordinates of a vector in $V$.
