# Perfect tensors from a skew transport and a perfect off-diagonal block

Write \(C_s\) for the contraction of a tensor \(s\) (`tensorContraction`).

## Functionals and multiples of an ideal

- `mem_of_mem_smul_top`: a linear functional maps \(IM\) into \(I\).
- `mem_smul_top_dual_iff`: on a finite free module \(M\), a functional lies in
  \(I\cdot M^\vee\) exactly when all of its values lie in \(I\). For the reverse
  direction, expand the functional in a dual basis
  (`Module.Basis.sum_dual_apply_smul_coord`).

## Perfectness from a skew transport

`tensorContraction_bijective_of_skew`. Let \(R\) be a local ring with maximal
ideal \(\mathfrak m\), and let \(M\), \(N\) be finite free of the same rank. The
data are:

- \(\iota_F\colon F\to M\) with a retraction \(p\), and
  \(\pi\colon M\to Q\) surjective with \(\ker\pi\subseteq\operatorname{im}\iota_F\);
- \(\iota_G\colon G\to N\) with a retraction \(q\);
- \(t\in M\otimes N\) and \(\beta\in Q\otimes G\) with
  \((\pi\otimes1)(t)=(1\otimes\iota_G)(\beta)\), and \(C_\beta\) bijective;
- a linear map \(L\colon N\to M\) such that \(t'=(1\otimes L)(t)\) satisfies
  \(\operatorname{swap}(t')=-t'\);
- for every \(f\in F\) some \(g\in G\) with
  \(\iota_F f-L(\iota_G g)\in\mathfrak mM\).

Then \(C_t\colon M^\vee\to N\) is bijective.

### Proof

By `bijective_of_reduction_injective` it suffices to show that
\(C_t\varphi\in\mathfrak mN\) implies \(\varphi\in\mathfrak mM^\vee\).

1. We have \(C_{t'}=L\circ C_t\). Skewness gives
   \(\varphi(C_{t'}\psi)=-\psi(C_{t'}\varphi)\) for all \(\psi\)
   (`tensorContraction_flip`). Hence \(\varphi(C_{t'}\psi)\in\mathfrak m\).
2. For \(g\in G\) choose \(\psi\) with \(C_\beta\psi=g\). Then
   \(C_t(\psi\circ\pi)=\iota_Gg\) (`tensorContraction_comp_quotient`), so
   \(\varphi(L\iota_Gg)\in\mathfrak m\). With the last hypothesis,
   \(\varphi(\iota_Ff)\in\mathfrak m\) for all \(f\).
3. Split \(\varphi=\varphi_1+\varphi_2\) with \(\varphi_2=\varphi\circ\iota_F\circ p\).
   The values of \(\varphi_2\) lie in \(\mathfrak m\), so
   \(\varphi_2\in\mathfrak mM^\vee\). Also \(\varphi_1\circ\iota_F=0\), so
   \(\varphi_1=\psi\circ\pi\) for some \(\psi\).
4. Then \(\iota_G(C_\beta\psi)=C_t\varphi_1\in\mathfrak mN\). Applying \(q\) gives
   \(C_\beta\psi\in\mathfrak mG\). Applying \(C_\beta^{-1}\) gives
   \(\psi\in\mathfrak mQ^\vee\), hence \(\varphi_1\in\mathfrak mM^\vee\).

## The annihilator of the first submodule

`tensorContraction_mem_range_iff`: let \(C_t\) be injective, \(\pi\) surjective
with \(\ker\pi\subseteq\operatorname{im}\iota_F\) and \(\pi\circ\iota_F=0\). Let
\((\pi\otimes1)(t)=(1\otimes\iota_G)(\beta)\) with \(C_\beta\) surjective. Then
\(C_t\varphi\) lies in the image of \(\iota_G\) exactly when \(\varphi\) vanishes
on the image of \(\iota_F\).

- If \(\varphi\) vanishes on \(F\), it factors as \(\psi\circ\pi\), and
  \(C_t\varphi=\iota_G(C_\beta\psi)\).
- Conversely, suppose \(C_t\varphi=\iota_Gg\). Write \(g=C_\beta\psi\). Then
  \(C_t\varphi=C_t(\psi\circ\pi)\), and injectivity gives
  \(\varphi=\psi\circ\pi\), which vanishes on \(F\).
