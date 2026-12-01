# Perfect tensors from perfect off-diagonal blocks

Let \(R\) be a commutative ring. Consider linear maps
\(\iota_F\colon F\to M\), \(\pi_M\colon M\to Q\), \(\iota_G\colon G\to N\) and
\(\pi_N\colon N\to T\), a tensor \(t\in M\otimes N\) and two block tensors
\(\beta_1\in Q\otimes G\), \(\beta_2\in F\otimes T\), related by
\[
(\pi_M\otimes 1)(t)=(1\otimes\iota_G)(\beta_1),\qquad
(1\otimes\pi_N)(t)=(\iota_F\otimes 1)(\beta_2).
\]
Write \(C_s\) for the contraction of a tensor \(s\) (`tensorContraction`): for
\(s\in X\otimes Y\) it sends a functional \(\varphi\) on \(X\) to
\((\varphi\otimes 1)(s)\).

- `quotient_tensorContraction`: \(\pi_N(C_t\varphi)=C_{\beta_2}(\varphi\circ\iota_F)\).
- `tensorContraction_comp_quotient`:
  \(C_t(\psi\circ\pi_M)=\iota_G(C_{\beta_1}\psi)\).

Both follow from the naturality of contraction (`tensorContraction_map`).

- `tensorContraction_mem_ker_iff`: if \(C_{\beta_2}\) is injective, then
  \(C_t\varphi\in\ker\pi_N\) exactly when \(\varphi\) vanishes on the image of
  \(\iota_F\).
- `tensorContraction_bijective_of_blocks`: \(C_t\) is bijective under these
  hypotheses:
  - \(\pi_M\) is surjective with kernel inside the image of \(\iota_F\);
  - \(\iota_G\) is injective and \(\ker\pi_N\) lies inside its image;
  - every functional on \(F\) extends along \(\iota_F\);
  - both \(C_{\beta_1}\) and \(C_{\beta_2}\) are bijective.

## Proof

Injectivity. If \(C_t\varphi=0\), the first item shows that \(\varphi\)
vanishes on \(F\). So \(\varphi=\psi\circ\pi_M\) for a functional \(\psi\) on
\(Q\), obtained through \(M/\ker\pi_M\cong Q\). Then
\(\iota_G(C_{\beta_1}\psi)=0\), hence \(\psi=0\).

Surjectivity. Given \(n\in N\), choose \(\chi\) with
\(C_{\beta_2}\chi=\pi_N(n)\) and extend it to \(\varphi_0\) on \(M\). Then
\(n-C_t\varphi_0\) lies in \(\ker\pi_N\), so it equals \(\iota_G(g)\). Choose
\(\psi\) with \(C_{\beta_1}\psi=g\). Then
\(C_t(\varphi_0+\psi\circ\pi_M)=n\).

## Interchanging the factors

`tensorContraction_bijective_of_comm`: for finite free \(M\) and \(N\), the
contraction \(M^\vee\to N\) of \(t\) is bijective when the contraction
\(N^\vee\to M\) of the interchanged tensor is bijective. Write \(e\) for the
second contraction. Then the first is the transpose of \(e\) followed by the
inverse of the evaluation isomorphism \(N\cong N^{\vee\vee}\)
(`tensorContraction_flip`, `Module.evalEquiv`).
