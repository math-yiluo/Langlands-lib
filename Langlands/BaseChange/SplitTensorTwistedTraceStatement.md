# Twisted trace of a split tensor test

`Langlands.BaseChange.SplitTensorTwistedTraceStatement.{uF,uV}` states the
character identity for pure tensor tests at a split cyclic place. Let
`F : Type uF` be a nonarchimedean local field, let `n m : ℕ`, and put
`E = Fin (m + 1) → F` with `σ = splitCyclicShift F (m + 1)`. Both
general linear groups carry their Borel σ-algebras. The Haar measures
`μF` on `GeneralLinear n F` and `μE` on `GeneralLinear n E` satisfy
`IsSplitProductHaar μF μE`.

Let `ρ` be a representation of `GeneralLinear n F` on a complex vector
space `V : Type uV`, with admissibility witness `hρ`, and let `hTensor`
witness the admissibility of
`splitTensorRep (l := m + 1) ρ`. For a family `ψ` of Schwartz–Bruhat
functions on `GeneralLinear n F` indexed by `Fin (m + 1)`, supply a
Schwartz–Bruhat function `φ` on `GeneralLinear n E` and a pointwise
equality `φ g = splitTensor (fun i => ⇑(ψ i)) g` for every `g`. The
proposition asserts

```lean
twistedDistribution μE (splitTensorRep ρ) hTensor
    (splitTensorShift V (m + 1)).toLinearMap φ =
  Character.distribution μF ρ hρ (convolutionProduct μF ψ)
```

The same `μF` defines both the convolution and the lower integrated
action. The forward intertwiner `A = splitTensorShift V (m + 1)` satisfies
`A ∘ Π(g) = Π(g^σ) ∘ A` for `Π = splitTensorRep ρ`, by
`splitTensorShift_comp`. Its output at tensor coordinate `i` is the input
at `i + 1` modulo `m + 1`.

## Integration and trace

Write \(T_i\) for the integrated action of \(\psi_i\) with respect to
\(\mu_F\). Under `splitGLCoordinates_measurePreserving`, the upper
integral uses the product measure. Applied to a pure tensor of vectors,
the integrated action of \(\phi\) factors as \(\bigotimes_i T_i\). This
factorization follows by taking the finite sums for the algebraic
integrals of the locally constant orbit maps on the compact supports.

A common compact open subgroup of left invariance for the finitely many
tests gives a finite-dimensional fixed space \(W\) containing every
image \(T_i(V)\). The shifted operator \((\bigotimes_i T_i)\circ A\)
has image in the tensor power of \(W\), so its finite-rank trace can be
computed there. In a tensor basis indexed by tuples \(a\) of basis
indices of \(W\), the diagonal coefficient at \(a\) is
\(\prod_{i=0}^{m}(T_i)_{a_i,a_{i+1}}\), with \(a_{m+1}=a_0\).
Summing over \(a\) gives the trace of \(T_0\circ \cdots \circ T_m\) on
\(W\). By `Hecke.integratedAction_convolution` this composition is the
action of `convolutionProduct μF ψ`, in coordinate order. In degree one
the shift is the identity and the convolution consists of \(\psi_0\).

## Sources

- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory
  of the Trace Formula* (1989), Chapter 1, §5, printed pp. 48–50
  (PDF pp. 62–64), gives the coordinate shift and ordered convolution.
  Section 6.3, printed p. 56 (PDF p. 70), uses the split-place Shintani
  identity. Source `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
- Henniart–Lemaire, *Changement de base et induction automorphe pour
  GL_n en caractéristique non nulle* (2011), II.2.8, printed p. 68
  (PDF p. 76), gives the tensor trace comparison. II.2.15–16, printed
  pp. 76–78 (PDF pp. 84–86), specializes it to product Haar at a split
  place for the level-zero cuspidal setup and its prescribed tests.
  The operator written in II.2.15 satisfies
  \(\Pi(g^\sigma)=A^{-1}\Pi(g)A\), so its inverse is the forward
  intertwiner used here. The finite-rank calculation gives the
  compact-test identity for the supplied admissible representations.
  Source `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
  SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
