# Complex coordinates for the local Weil kernel

The complex kernel in the archimedean cases of Mœglin–Waldspurger, vol. II,
X.9, p. 1253, has two coordinate systems here. The complex single-place map
$u$ uses the chosen embedding of the completion. The local Weil map uses a
specified continuous extension $\psi_w$. Their transition $t$ comes from a
continuous field endomorphism of $\mathbb C$, hence is the identity or
complex conjugation. In particular it is involutive and commutes with
conjugation.

Write $k$ for the local map on the complex kernel and $i$ for the inclusion
of idèle classes. The local reciprocity convention gives
$k(t(z))=i(u(z)^{-1})$. If $R$ retracts $u$, define $r(a)=t(R(a))^{-1}$.
Then $i(a)=k(z)$ forces $a=u(t(z))^{-1}$ by injectivity of $i$, and so
$r(a)=z$. The formula preserves the conjugation relation for any pair of
classes satisfying it under $R$. This is `kernel`. The separate identity
`projection_inclusion` follows from exactness of the relative Weil group.
