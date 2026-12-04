# Root products for an arbitrary parabolic orbit

Module `Langlands.Covering.KazhdanPatterson.KPLeviVanishingRootModulus`,
namespace `Langlands.KazhdanPatterson`.

For a minimal representative \(w\) of \(W_J\backslash W_K/W_I\) (an element
of `KPLeviMinimalReps I J K`) with \(I,J\subseteq K\), write
\(I_w=\texttt{vanishingRoots}\ I\ J\ w\) and
\(J_w=\texttt{conjugateRoots}\ I_w\ w\).

## Results

- `conjugateVanishingBlock_lt_iff`: for coordinates \(a,b\) in one
  \(J\)-block, the \(J_w\)-block of \(a\) precedes that of \(b\) exactly when
  the \(I\)-block of \(w^{-1}(a)\) precedes that of \(w^{-1}(b)\).
- `leviRadical_entryProduct_balance_vanishing`: for a function \(f\) on
  pairs of coordinates with values in a commutative group and
  \(f(b,a)=f(a,b)^{-1}\),
  \[
    \prod_{V}f\cdot\prod_{U}f\circ(w\times w)\cdot
    \prod_{N}f\circ(w\times w)
    =\Bigl(\prod_{X}f\Bigr)^2\prod_{T}f,
  \]
  where \(V\) is `leviRadicalEntries J K` (the radical of \(P_J\cap M_K\)),
  \(U\) is `leviRadicalEntries I K`, \(N\) is
  `leviRadicalEntries I_w I` (the radical of \(P_{I_w}\cap M_I\)),
  \(X\) is `orbitRadicalEntries I J K w` (the entries of \(V\) satisfying
  the zero pattern of \(\dot wP_I\dot w^{-1}\)), and \(T\) is
  `leviRadicalEntries J_w J`.

## Proof

After transport by \(w\), the entries of \(U\) and \(N\) are the pairs
\((a,b)\) in one \(K\)-block with \(w^{-1}(a)\) in an earlier \(I\)-block
than \(w^{-1}(b)\), respectively in the same \(I\)-block and an earlier
\(I_w\)-block. The proof compares the products pointwise by the relative
position of the \(J\)-blocks of \(a\) and \(b\). If \(a\) lies in an earlier
\(J\)-block, the entries of \(U\) and \(N\) together are those of \(X\). If
\(a\) and \(b\) lie in one \(J\)-block, \(N\) contributes nothing and \(U\)
gives \(T\) (`conjugateVanishingBlock_lt_iff`). If \(a\) lies in a later
\(J\)-block, \(N\) contributes nothing and \(U\) gives the transposes of the
entries \(Y\) of \(V\) outside \(X\). Since \(\prod_V f=\prod_X f\prod_Y f\)
and the transposes give \((\prod_Y f)^{-1}\), the identity follows. When
\(w\) carries \(I\)-blocks into \(J\)-blocks, \(N\) is empty and the identity
is `leviRadical_entryProduct_balance`.
