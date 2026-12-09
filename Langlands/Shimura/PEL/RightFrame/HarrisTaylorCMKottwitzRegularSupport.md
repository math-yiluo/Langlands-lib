# Regular Hecke support at one finite place

`HasRegularSupportAt` is a predicate on the presentation \((s,c)\) of the
finite Hecke element \(\sum_{g \in s} c(g)[K_U g K_U]\) at the ordinary
level \(K_U=(\operatorname{inverseOpposite}(U.\mathrm{obj})).\mathrm{subgroup}\).
It takes a prime \(q_0\), an unramified chart `cq` at \(q_0\), and a single
place \(w\) of the CM field \(F\) above \(q_0\). For each \(g\in s\) with
\(c(g)\ne 0\) it takes all \(k_1,k_2\in K_U\), projects \(k_1 g k_2\) by
`finiteLocalMap` to \(G(\mathbb Q_{q_0})\), and requires
`KottwitzLocal.IsRegularAtPlace cq w` of that projection. The coefficient
type needs a zero for the predicate. Every point in the support of the
presented Hecke function lies in one of the tested double cosets.

For the finite test in Kottwitz's count, one uses \(q_0\) away from the
Frobenius prime \(p_0\). With the factorized level
\(K_U=L_{p_0}\times K^{p_0}\), the support of
\(f_j\otimes 1_{K^{p_0}}\) projects at \(q_0\) into the \(q_0\)-image of
\(K_U\). Multiplying a point of a supported double coset by a point of that
test's support therefore gives the \(q_0\)-component of another point of the
same double coset. This preserves the regularity condition in the finite
test \(h*(f_j\otimes 1_{K^{p_0}})\).

A nonzero ordinary orbital contribution then gives a conjugate meeting
this support. In (5.1), the away-from-\(p_0\) component in the orbital
integral is stably conjugate to the corresponding component of the
rational representative \(\gamma_0\). Geometric conjugation preserves the
matrix characteristic polynomial at \(w\), so the image of \(\gamma_0\)
satisfies `IsRegularAtPlace cq w`. Its reduced characteristic polynomial
over \(F\) is consequently separable. The conclusion at the Frobenius prime
is the one stated in `RegularAtPlaceRationalStatement`, and the same
polynomial argument gives regularity at infinity. Thus every contributing
rational class in the restricted comparison uses regular orbital values.
Labesse's choice of a regularly supported local function at a single
auxiliary place \(v_3\) in the global trace comparison is the source of the
support condition.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), 653–665. §3, Lemma 3.1,
  printed pp. 658–659, §4, Lemma 4.1, p. 660, and §5, (5.1), including
  condition (a) on p. 662, and (5.2), pp. 661–663.
  Source `kottwitz-1992-lambda-adic-simple-shimura`,
  SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le
  changement de base stable*, Duke Math. J. 61 (1990), 519–530. The
  matching convention is in §2, printed pp. 520–522, and the auxiliary
  support condition is in §6, p. 528. Source `labesse-1990-fonctions-elementaires`,
  SHA-256 `ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
