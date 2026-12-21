# Jacquet transfer from large central translates

Hiraga, *On functoriality of Zelevinski involutions*, Theorem 5.6,
pp. 1641–1642, compares characters at large powers of a contracting
central element and then returns to exponent zero. The normalized
Jacquet identity used in Xu, Appendix A, p. 947, (A.2), sums over
admissible Weyl classes. `OrderedJacquetStatement` gives a sufficient
criterion in terms of tests for the corresponding unsigned identity.
The lifting hypothesis below is an additional requirement of this
formulation with matching ordered tensors.

## Inputs

`SpectralPair` is the equality of the ambient virtual character at a
supported test with the product of the ordered virtual characters on each
matching pair, using the chosen keys. `Realizes` identifies matching with
the orbital integrals of `OrderedLevi`. `SmoothTransfer` requires, for
each ambient parabolic $p$ and Weyl label $z$, a linear choice of a
product-space test matching each supported Levi test. Only its values on
the supported subspace are constrained.

Write $J_p(v)$ for the normalized Jacquet distribution on the ambient
Levi and $J_z(v_+,v_-)$ for `jacquetPair`, the tensor product of the
normalized Jacquet distributions for the ordered parabolics attached to
$z$. Write $L_b h(m)=h(b^{-1}m)$. For each supported $h$ and each family
$k_z$ of tests matching $h$ at the respective Levis, `Lifts` requires
central elements $b,d_z$ of the ambient and product Levis, nonzero
scalars $\chi_z$, and finite families $(f_{nj},t_{nj})$ at each $n$.
For all sufficiently large $n$, every $f_{nj}$ must be supported on the
selected component and match the tensor of $t_{nj}$ in group orbital
integrals. For every $v$ and every $v_+,v_-$, respectively, one requires
the eventual identities
\[
 J_p(v)(L_{b^n}h)=\sum_j \Theta_v(f_{nj}),\qquad
 \sum_z \chi_z^n J_z(v_+,v_-)(L_{d_z^n}k_z)
  =\sum_j \Theta_{v_+}(t_{nj,+})\Theta_{v_-}(t_{nj,-}).
\]
The family is chosen independently of the characters. The lower bounds on
$n$ may depend on them. The intended translates come from contracting
central elements, with scalars allowing for changes of transfer factors.
Only centrality and the displayed eventual conditions enter the criterion.
In particular the availability of lifts by matched **pairs**, even for
arbitrary product-space $k_z$, must be checked separately.

## Conclusion

Given `Realizes`, `SmoothTransfer` and `Lifts`, the statement asks that
`SpectralPair` imply, for every $p$, the existence of distributions $U_z$
on its Levi transferring $J_z(v_+,v_-)$, with
\[
 J_p(v)(h) = \sum_z U_z(h)
\]
on every supported $h$. The intended reasoning is that the two sums of
ambient values agree by matching. Admissibility makes the translated
traces matrix coefficients of invertible finite-dimensional operators,
so eventual equality extends to zero. Varying one $k_z$ shows independence
of the transfer choice. No alternating sum occurs in the statement.
