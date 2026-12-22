# Primes not dividing the square length of a coroot

Let \(P\) be a finite root datum with roots \(\alpha_i\) and coroots \(\alpha_i^\vee\). Its
canonical coroot form (`RootPairing.CorootForm`) is
\((x,y)=\sum_k\langle\alpha_k,x\rangle\langle\alpha_k,y\rangle\), so that
\[
(\alpha_i^\vee,\alpha_i^\vee)=\sum_k\langle\alpha_k,\alpha_i^\vee\rangle^2
\]
(`corootForm_coroot_self`). This value is at least \(4\), the term of the root \(\alpha_i\)
itself being \(\langle\alpha_i,\alpha_i^\vee\rangle^2=4\) (`four_le_corootForm_coroot`).

The main theorem, `not_dvd_corootForm_coroot`, says: if \(P\) is reduced and \(p\) is a
prime with \(3(h_c-1)<p\) for the Coxeter bound \(h_c\) (`Ngo.coxeterBound`) of every base
\(c\) of the dual datum `P.flip`, then \(p\nmid(\alpha_i^\vee,\alpha_i^\vee)\) for every
index \(i\).

## Long coroots

Let \(b\) be a base of \(P\) for which \(\alpha_i^\vee\) is dominant, that is,
\(\langle\alpha_j,\alpha_i^\vee\rangle\ge0\) for every simple root \(\alpha_j\).

- `pairing_nonneg_of_isPos`: then \(\alpha_i^\vee\) is nonnegative on every positive root,
  since a positive root is a nonnegative integral combination of simple roots.
- `sum_isPos_pairing_simple`: for a simple index \(l\) of a reduced datum,
  \(\sum_{\alpha_k>0}\langle\alpha_k,\alpha_l^\vee\rangle=2\). The simple reflection
  \(s_l\) permutes the positive roots other than \(\alpha_l\) and negates their pairing with
  \(\alpha_l^\vee\), so those terms cancel in pairs and only \(\langle\alpha_l,\alpha_l^\vee\rangle=2\)
  remains.
- `corootForm_coroot_eq_of_long`: if in addition
  \(|\langle\alpha_k,\alpha_i^\vee\rangle|\le1\) for all roots \(\alpha_k\neq\pm\alpha_i\), then
  \[
  (\alpha_i^\vee,\alpha_i^\vee)=4\bigl(1+\operatorname{ht}(\alpha_i^\vee)\bigr),
  \]
  the height taken in the dual base `b.flip`. Indeed the pairings of the positive roots
  with \(\alpha_i^\vee\) are \(0\), \(1\) or (for \(\alpha_i\) itself) \(2\), so their squares
  sum to \(\sum_{\alpha_k>0}\langle\alpha_k,\alpha_i^\vee\rangle+2\); writing \(\alpha_i^\vee\) in
  the simple coroots and using the previous item, that sum is \(2\operatorname{ht}(\alpha_i^\vee)\).
  The negative roots contribute the same amount again.

`height_add_one_le_coxeterBound` records that \(\operatorname{ht}_c(\alpha)+1\le h_c\) for
every root and base \(c\).

## The induction

`not_dvd_corootForm_coroot` first derives \(3<p\) from the Coxeter test applied to the base
of `P.flip` dual to the face base of `RootDatumCoweightFace.coweightFace P α_i^∨`, using that
\(\alpha_i^\vee\) and \(-\alpha_i^\vee\) have heights of opposite signs. It then argues by strong
induction on \((\alpha_i^\vee,\alpha_i^\vee)\).

- If \(|\langle\alpha_k,\alpha_i^\vee\rangle|\le1\) for all \(\alpha_k\ne\pm\alpha_i\), choose the
  face base for which \(\alpha_i^\vee\) is dominant. The value is \(4(1+\operatorname{ht}(\alpha_i^\vee))\)
  with \(1\le 1+\operatorname{ht}(\alpha_i^\vee)\le h_c<p\). A prime \(p>3\) divides neither
  factor, so \(p\) does not divide the value.
- Otherwise some root \(\alpha_k\ne\pm\alpha_i\) has \(\langle\alpha_k,\alpha_i^\vee\rangle=\pm m\) with
  \(m\in\{2,3\}\). In a reduced finite root datum the pair
  \((\langle\alpha_i,\alpha_j^\vee\rangle,\langle\alpha_j,\alpha_i^\vee\rangle)\) for roots
  \(\alpha_j\ne\pm\alpha_i\) is \((0,0)\) or one of \(\pm(1,1)\), \(\pm(1,2)\), \(\pm(2,1)\),
  \(\pm(1,3)\), \(\pm(3,1)\) (`pairing_pairing_mem`, from Mathlib's classification of the
  pairings of a crystallographic reduced root pairing), so
  \(\langle\alpha_i,\alpha_k^\vee\rangle=\pm1\) with the same sign. The identity
  \((\alpha_i^\vee,\alpha_i^\vee)\langle\alpha_i,\alpha_k^\vee\rangle
  =(\alpha_k^\vee,\alpha_k^\vee)\langle\alpha_k,\alpha_i^\vee\rangle\)
  (`corootForm_mul_pairing_comm`, from the invariance of the form under reflections,
  `corootForm_mul_pairing`) gives \((\alpha_i^\vee,\alpha_i^\vee)=m(\alpha_k^\vee,\alpha_k^\vee)\).
  The smaller value \((\alpha_k^\vee,\alpha_k^\vee)\) is prime to \(p\) by induction, and so is
  \(m\) because \(p>3\).

The bound \(3(h_c-1)<p\) is the Coxeter part of Waldspurger's condition on good primes;
`Langlands.Endoscopy.Weighted.WaldspurgerCorootLength` applies this module to every reduced root
datum of rank at most \(N\) under `WaldspurgerGood N p`.
