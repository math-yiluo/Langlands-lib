# Finite intertwining expansions of full-source Bruhat cells

Fix standard Bruhat constant-term data `b` for an inducing index `I` and a target
index `J`, a compact subgroup `K` that is Iwasawa for the minimal parabolic and for
the parabolic of `I`, and a square-integrable inducing form `φ` on the parabolic of
`I`. `FullSourceIntertwiningExpansionStatement` takes the Library statement
`IntertwiningSquareIntegrableExpansionStatement` as a hypothesis, together with
maximality of `K` and closedness of the matrix representation. For every Bruhat
cell `w` whose source intersection is the whole inducing parabolic
(`b.FullSourceIndex`) it gives

- finitely many square-integrable inducing forms `ψ q` on the target intersection
  parabolic of the cell, for the same `K`,
- scalar functions `coeff q` of the complex parameter of the inducing parabolic,
  meromorphic in linear coordinates with one domain of holomorphy `D` containing
  the imaginary parameters,

such that for all sufficiently regular parameters `λ` and all `g`

\[
\texttt{b.normalizedIntertwiningValue}\; w\; \varphi\; \lambda\; g
  = \sum_q \mathrm{coeff}_q(\lambda)\, \psi_q(g).
\]

Here `b.normalizedIntertwiningValue` is the integral of the cell multiplied by the
inverse height character of the target intersection at the transported parameter
`b.transportedParameter w λ`.

## Proof

`fullSourceIntertwiningExpansion` applies the hypothesis to the inducing parabolic
and the target intersection parabolic of the cell, with the Weyl representative and
Levi conjugation of the Bruhat piece. Three identifications turn the integral of
the cell into the intertwining operator of the hypothesis
(`exists_fullSourcePieceExpansion`). The source intersection is the whole inducing
parabolic, so its inclusion is the identity and the restricted parameter is `λ`.
The inducing form is invariant under the adelic points of the unipotent radical of
its parabolic, so the constant term along that radical, which enters the integral
of the cell, is `φ` itself (`constantTerm_eq_self_of_automorphicOn`). The inclusion
of the target intersection followed by the parabolic of `J` is the standard
parabolic of the target intersection index in the ambient group, so the height and
the domain of integration are those of the standard parabolic.

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107. On p. 2 the intertwining operator is defined by
  \([M(w,\lambda)\varphi]_{w\lambda}(g) = \int \varphi_\lambda(w^{-1}ug)\,du\): the
  integral computes `M(w, λ)φ` with the height twist at the transported parameter
  `wλ` attached, and (1.1) 2) on the same page recalls that `λ ↦ M(w, λ)φ` takes
  values in a finite-dimensional space, is meromorphic, and is holomorphic around
  the imaginary parameters. The integral of a Bruhat cell is this twisted
  integral, and `b.normalizedIntertwiningValue` removes the twist, which is why
  the expansion is stated for the normalized value. The operators
  `M(w, λ) : A²_P(G) → A²_Q(G)` are recalled again in the first paragraph of
  §4.1, p. 16, and the full-source cells are the terms
  `E^Q_{Q_s}(·, M(s, λ)φ, sλ)`, `s ∈ W(P, Q)`, of (4.3) on that page.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
  series*, in *On Certain L-Functions*, Clay Math. Proc. 13 (2011), §2, "Working
  hypothesis", printed p. 312 (PDF p. 321). For `φ ∈ A²_P` the working hypothesis
  gives, near every parameter and after multiplication by a power of a product of
  linear forms, a holomorphic function with values in a finite-dimensional
  subspace of `A²_Q` determined by the `K`- and `𝔷`-types of `φ`; the paragraph
  after it states that `M(w, λ)` is unitary, hence holomorphic, at imaginary
  parameters. This is the source of the finite expansion with coefficients
  holomorphic near the imaginary axis, formalized as the Library statement
  `IntertwiningSquareIntegrableExpansionStatement`. Lapid fixes one maximal
  compact subgroup in good position (p. 311); the theorem here applies the
  Library statement, as an explicit hypothesis, to its stated compact subgroup.

The hypothesis `IntertwiningSquareIntegrableExpansionStatement` is not proved in
this file.
