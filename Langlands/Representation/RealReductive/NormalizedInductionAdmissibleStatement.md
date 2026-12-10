# Admissibility of normalized induction from a finite-dimensional representation

`NormalizedInductionAdmissibleStatement` asserts that normalized parabolic
induction from a finite-dimensional representation is admissible. The setting:

- `R : RealReductiveGroup 𝔸 G` is a linear real reductive group, with
  `K = R.maximalCompact`;
- `P` is any parabolic pair of `R`;
- `σ` is a Hilbert representation of the zero Levi subgroup `P.zeroLeviSubgroup` on a
  finite-dimensional space;
- `ν` is any complex exponent.

Then `P.normalizedInductionRep σ ν` is admissible for `K` in the sense of
`IsAdmissibleLC`: for every continuous finite-dimensional matrix representation `τ` of
`K`, the linear maps from `ℂ^d` to the induced space that intertwine `τ` with the
action are a finite-dimensional space.

The statement makes no assumption of inner type, unitarity or irreducibility. For the
principal series of a minimal parabolic pair, where `σ` is irreducible, unitary and
finite-dimensional (`MinimalPrincipalSeriesData`), this is the admissibility of
`d.frechetRepresentation`: that representation has the same action as
`P.normalizedInductionRep d.inducing d.exponent`.

## Source and route

The source is Frobenius reciprocity for the compact picture: Knapp, *Representation
Theory of Semisimple Groups* (1986), the compact picture of §VII.1, printed p. 169, and
Proposition 8.4 with its proof, printed pp. 207–208 (equation (8.9) on p. 207, the
multiplicity count by Frobenius reciprocity on p. 208), and Wallach, *Real Reductive
Groups I* (1988), 5.2.1–5.2.2, printed pp. 140–141. The Library realizes the induced
space `normalizedInductionSpace P σ ν` as a closed subspace of `L²(K, σ.Space)`, with
`K` acting by left translations (`normalizedInductionRep` extends `(kF)(x) = F(k⁻¹x)`).
By the Peter–Weyl theorem, each irreducible representation `ρ` of `K` occurs in
`L²(K)` under left translations with multiplicity `dim ρ`. A `d`-dimensional test
representation `τ` is a finite direct sum of `m_ρ` copies of irreducibles `ρ`, with
`Σ m_ρ · dim ρ = d`. With `n = dim σ.Space`, the intertwiners from `τ` into
`L²(K) ⊗ σ.Space` therefore form a space of dimension `n · Σ m_ρ · dim ρ = n · d`.
The equivariant inclusion of the induced subspace into `L²(K, σ.Space)` shows that
the intertwiners from `τ` into the induced space form a finite-dimensional space of
dimension at most `d · dim σ.Space`.

This file states the theorem and does not prove it.
