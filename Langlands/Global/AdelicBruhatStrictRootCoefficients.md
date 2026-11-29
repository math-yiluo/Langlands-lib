# Strict signs of Weyl-transported source root coefficients

Fix a minimal representative \(w\) of a standard parabolic double coset
with source index \(I\) and target index \(J\). Write \(I_w\) for the
source intersection index. `ProperSourceRoot w` consists of the simple
roots in \(I\) outside \(I_w\).

`exists_nonnegative_weylRoot_coefficients` uses minimality to show that
\(w\alpha\) is positive for every \(\alpha\) in this type. It writes
\(w\alpha=\sum_\beta n_{\alpha\beta}\beta\) with \(n_{\alpha\beta}\) natural
numbers. If all its coefficients outside \(J\) vanished, the pairing
with a standard cocharacter for \(J\) would vanish. The Coxeter
intersection criterion
`mem_intersectionSubset_iff_pairing_eq_zero` would then put \(\alpha\)
in \(I_w\).

`BruhatStrictRootCoefficientStatement` takes a negative real coefficient
\(d_\alpha\) for every \(\alpha\) in \(I\setminus I_w\). Its proof uses
\(c_\beta=\sum_\alpha d_\alpha n_{\alpha\beta}\), which is nonpositive.
Since \(I_w\) is proper in \(I\), there is an omitted source root.
Its positive coefficient at a root outside \(J\) makes the corresponding
\(c_\beta\) strictly negative. The coefficient identity holds after
evaluation by any additive real functional on the torus character lattice.
In particular, when the functional vanishes on \(J\), only the
complementary simple roots contribute.

This is the root-coefficient step in Lapid's Lemma 6. In that proof the
negative source coefficients come from the square-integrability
criterion, and the transported roots are restricted to the target
split component. The Lean theorem takes the source coefficients as data
and gives the strict sign in the simple-root coordinates used in
Delorme's cone bound.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), Lemma 6, pp. 322–323.
- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107, (4.4), p. 17, and the proof of Lemma 5.1, pp. 18–19.
