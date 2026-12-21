# Block valuations of the standard Levi subgroups

The module `Langlands.Endoscopy.GenericIntertwining.BlockValuation` defines, for the standard
Levi subgroups of the p-adic matrix models of the classical groups, the vector of normalized
orders of the determinants of the diagonal blocks. It is the coordinate form of
Harish-Chandra's map `H_M : M(F) → a_M` used to define the twists `π_λ` of a representation
`π` of `M(F)`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3: `a*_{M,ℂ} = X(M)_F ⊗ ℂ` (p. 80) and, for
`λ ∈ a*_{M,ℂ}`, `π_λ(m) = π(m) e^{λ(H_M(m))}` (p. 82), where `e^{⟨χ, H_M(m)⟩} = |χ(m)|` for
rational characters `χ` of `M` (Harish-Chandra's map).
For the standard Levi `M = GL_{n_1} × ⋯ × GL_{n_k} × G₋` of a classical group, the block
determinants generate the rational characters of the general linear factors. `G₋` has no
nontrivial rational character, except when it is the split torus `SO_2` (see the exception
under Conventions). Outside that case `π_λ = π ⊗ |det_1|^{λ_1} ⊗ ⋯ ⊗ |det_k|^{λ_k}`. For unitary groups (C. P. Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, Mem. AMS 235 (2015), §3.3) the blocks are general linear groups
over the quadratic extension `E` and the absolute value is that of `E`.

## Definitions

- `BlockValuation.levi B v : B.Levi R →* Multiplicative (Fin B.length → ℤ)`: for a block shape
  `B` of `GL_n` and a homomorphism `v : Rˣ →* Multiplicative ℤ`, the map
  `(m_i)_i ↦ (v(det m_i))_i` on `∏_i GL_{n_i}(R)`. It is a homomorphism because the determinant
  of each block is.
- `BlockValuation.ofComap B v f`: for a homomorphism `f : G →* GL_n(R)`, the same map on the
  preimage under `f` of the embedded block Levi subgroup `B.leviSubgroup R`, reading `f(m)` as
  an element of `∏_i GL_{n_i}(R)` through `B.leviEquiv R`.
- `splitBCBlockValuation F b c`: on the standard Levi `(SplitBC.standardParabolic F c).M` of
  `SplitBC.points b n F` (`Sp_{2n}` or `SO_{2n+1}`), with `B = shape (SplitBC.cutLabel b c)` and
  `v` the normalized order `ordUnits` of the canonical local-field structure of `F`.
- `evenOrthogonalBlockValuation F s`: on the standard Levi
  `(EvenOrthogonal.MatrixModel.standardParabolic F s).M` of quasi-split `SO_{2m+2}`; that Levi
  is the conjugate by `basis s` of the block Levi of the label shape of `s`, so the blocks are
  read from `(basis s)⁻¹ g (basis s)`.
- `unitaryBlockValuation F E b c`: on the standard Levi
  `(QuasiSplitUnitary.standardParabolic F E b c).M`, with the normalized order of `E`.

## Conventions

The index set is the set of all blocks of the self-dual label shape, not only the `k` general
linear blocks of the source. Mathematically, for `m` in the standard Levi of one of these
groups, the block with label `ℓ` and the block with label `-ℓ` have determinants inverse to
each other (for unitary groups, up to the Galois conjugation, which preserves the order), and
the block with label `0`, when present, has determinant of order zero. So the character
`m ↦ q^{-∑_i s_i H(m)_i}` attached to `s : Fin B.length → ℂ` is
`∏_{ℓ > 0} |det m_ℓ|^{s_ℓ - s_{-ℓ}}`. When the factor `G₋` of the block with label `0` has no
nontrivial unramified character, every twist `π_λ` of the source arises this way, and `s`
determines `λ` through a linear surjection. This module defines the maps and does not state
these facts.

One index is an exception. In the even orthogonal model with `d` a square, take a flag `s`
without wing whose cuts end at `m`. Then the block with label `0` is `2 × 2`, and `G₋` is the
split torus `SO_2 ≅ GL_1`. Its elements have determinant `1`, so
`evenOrthogonalBlockValuation F s` is trivial on that factor, and the characters above are
exactly the twists trivial on it. Mathematically, the stabilizer of such a flag also
stabilizes each isotropic line of the split middle plane. So this parabolic subgroup and its
Levi factor are those of either wing completion of `s`, whose label shape makes the middle
line a `GL_1` block. For this Levi, the wing index gives all twists.

With `q` the cardinality of the residue field of `F` (of `E` in the unitary case), the
normalized absolute value of `x` is `q^{-ord x}`, so `|det m_i|^{s_i} = q^{-s_i H(m)_i}`.
