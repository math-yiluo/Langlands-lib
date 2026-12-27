# Diagram automorphisms of classical dual groups and the adjoint action of a parameter

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointAlgebra`
proves the matrix identities behind the adjoint representation of a parameter
written as a dual cocycle in
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter`, and builds
that representation as a continuous representation on the dual Lie algebra
`lie k n`. Its last declaration, `adjointLiftEquiv_apply`, is the first clause of
`ClassicalAdjointParameterStatement`. All declarations are in the namespace
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint`.

The setting is Appendix A.6 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3 (pp. 151–156), where the dual group of a quasi-split
classical group acts on its Lie algebra through the parameter, the Weil group
acting through the diagram automorphism of the quasi-split form.

## The three diagram automorphisms

`twistGroup t` and `twistLie t` (defined in `ClassicalAdjointParameter`) are the
diagram automorphism of the dual group on invertible matrices and on matrices:
the identity for the split form, conjugation by the exchange `middle k n` of the
two middle coordinates for the nonsplit even orthogonal form, and
`g ↦ J (g⁻¹)ᵀ J⁻¹`, `X ↦ PinnedRoot.unitary X` with the alternating
antidiagonal `J = unitaryGram m` for the unitary form.

* `unitaryGramInv m = (-1) ^ (m - 1) • unitaryGram m` is the inverse of
  `unitaryGram m` (`unitaryGram_mul_inv`, `unitaryGram_inv_mul`), since
  `J² = (-1) ^ (m - 1)`; `unitary_eq` writes `PinnedRoot.unitary X` as
  `-(J Xᵀ J⁻¹)`, and `unitary_unitary` shows it is an involution.
* `twistGroup_mul`, `twistGroup_one`: each `twistGroup t` is multiplicative, so
  it underlies the group endomorphism `twistUnit t` of `GL`.
* `twistLie_conj`: `twistLie t (g X g⁻¹) = twistGroup t g · twistLie t X ·
  (twistGroup t g)⁻¹`, the compatibility of the automorphism with its
  differential.
* `twistLie_twistLie`, `twistLie_add`, `twistLie_smul`: `twistLie t` is a linear
  involution.
* `twistLie_mem`: when the form fits the Levi (`Twist.Fits`), `twistLie t`
  preserves `lie k n`. For the nonsplit even orthogonal form this uses that the
  middle exchange commutes with the antidiagonal reversal and preserves the Gram
  matrix (`middle_rev_even`, `gram_even_submatrix`).
* `conj_mem`: conjugation by an element of `group k n` preserves `lie k n`.

## The adjoint representation

For a parameter `φ : Parameter L t η` (a continuous cocycle
`φ (g h) = φ g · ˢφ h` with `ˢ` the diagram automorphism exactly when
`η g ≠ 1`) and a form character with `η ^ 2 = 1`:

* `Parameter.toFun_one`: `φ 1 = 1`; `Parameter.cocycle_unit` is the cocycle
  identity in `GL`; `val_eq_neg_one`: `η g = -1` when `η g ≠ 1`.
* `twistIf_mul`: applying the automorphism according to `η (g h)` is applying it
  according to `η h` and then `η g`, because `η ^ 2 = 1` and the automorphism is
  an involution.
* `adjoint_mul`, `adjoint_one`, `adjoint_add`, `adjoint_smul`: the maps
  `adjoint φ g X = φ g · ˢX · (φ g)⁻¹` form a linear action of `G` on all
  matrices of size `size k n`, packaged as `adjointRep hη φ`.
* `adjoint_mem`: when the form fits the Levi, `adjoint φ g` preserves `lie k n`
  (by `twistLie_mem` and `conj_mem`), giving the subrepresentation
  `adjointSub hη ht φ` with underlying submodule `lie k n`.

## Continuity

* `isContinuous_of_orbits`: a representation on a finite-dimensional complex
  topological vector space whose orbit maps `g ↦ ρ g v` are continuous is
  continuous in the sense of `FiniteRepresentation.IsContinuous`, through the
  matrix of `ρ g` in a basis.
* `adjoint_continuous`, `adjointRep_isContinuous`: the orbit maps of the adjoint
  action are continuous, since `φ`, inversion in `GL` and the locally constant
  choice of the automorphism (`η` is continuous with values `±1`) are.

`adjointLift hη ht φ : ArchimedeanLift.Continuous G` is the restriction of the
adjoint representation to `lie k n`, and `adjointLiftEquiv hη ht φ` identifies
its carrier with `lie k n` (definitionally). `adjointLiftEquiv_apply` states
that this identification intertwines the representation with `adjoint φ g`,
which is the first clause of `ClassicalAdjointParameterStatement`.
