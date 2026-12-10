# Construction of a minimal parabolic pair

`minimalParabolicPairExistence_of_restrictedRegular` proves `MinimalParabolicPairExistenceStatement`.
The Lie subalgebras of the finite-dimensional real Lie algebra are
well-founded under strict reverse inclusion. The zero subalgebra gives an
initial abelian subalgebra of `𝔭`, so there is a maximal one `𝔞`. If `Y` in
`𝔭` commutes with `𝔞`, their linear span is again abelian and contained
in `𝔭`. Maximality gives `Y ∈ 𝔞`.

The positive trace form associated to `R.dagger` makes each `ad X` for
`X ∈ 𝔞` symmetric. These operators commute by the Jacobi identity.
Their joint eigenspaces span the Lie algebra and form an independent
family, so only finitely many of them are nonzero. For each nonzero
weight `χ` with nonzero joint eigenspace, the proof chooses a nonzero
vector `Yχ` in that space. The linear map `X ↦ [X, Yχ]` has kernel
given by `χ(X) = 0`, which is a proper subspace of `𝔞`. A finite union
of proper real subspaces cannot cover `𝔞`, so an element `H` avoids all
these kernels. The zero eigenspace of `ad H` is the joint zero eigenspace,
by independence of the eigenspaces for the distinct eigenvalues of `ad H`.
This is the restricted regularity condition.

The proof transports `𝔞` to the ambient associative algebra to construct
`ParabolicPair R`. Each vector of `𝔞` lies in its centralizer, so a dagger-fixed
Lie vector that commutes with the centralizer commutes with `𝔞` and
belongs to `𝔞`. The equality of centralizers at `H` gives the regular
element field of the pair. Maximal abelianness gives
`ParabolicPair.IsMinimal`.

The construction follows Wallach, *Real Reductive Groups I* (1988),
§2.1.6, printed pp. 44–45, with the minimal pair given by the empty
subset of simple restricted roots in §§2.2.6–2.2.7, printed pp. 50–51.
