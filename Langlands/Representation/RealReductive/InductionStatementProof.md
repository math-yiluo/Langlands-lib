# Proof of `NormalizedInductionStatement`

The module `Langlands.Representation.RealReductive.InductionStatementProof` proves the statement
`Langlands.RealReductive.NormalizedInductionStatement` of the module
`Langlands.Representation.RealReductive.Induction`: the compact picture and the continuity of
normalized parabolic induction for linear real reductive groups (Knapp 1986, *Representation
Theory of Semisimple Groups*, Ch. VII, §1, printed p. 169, and §2, (3), printed p. 170).

Throughout, `R : RealReductiveGroup 𝔸 G` is a linear real reductive group with maximal compact
subgroup `K = R.maximalCompact` and normalized Haar measure `dk`, `P : ParabolicPair R` is a
parabolic pair, `σ` is a Hilbert representation of `M = P.zeroLeviSubgroup` on `E = σ.Space`
(not necessarily unitary) and `ν ∈ 𝔞*_ℂ`.

## Results

- `ParabolicPair.normalizedInductionSpace_eq_compact`:
  `P.normalizedInductionSpace σ ν = P.normalizedInductionCompact σ`. The left side is the
  closure in `L²(K, E)` of the restrictions to `K` of the smooth vectors of the induced picture;
  the right side is the space of the classes `f` with `f(k m) = σ(m)⁻¹ f(k)` for almost every
  `k`, for each `m ∈ K ∩ M` (both defined in the module `Induction`).
- `normalizedInductionStatement : NormalizedInductionStatement.{u, v, w}`, the target statement.

## Proof

The first conjunct is `normalizedInductionSpace_eq_compact`, proved by antisymmetry of `≤` on
submodules:

- `≤` is `normalizedInductionSpace_le_compact` (module `Induction`): the restriction to `K` of
  a smooth vector satisfies the covariance condition, and the compact picture is closed.
- `≥`: `normalizedInductionCompact_le_of_forall` (module `InductionDensity`) says that a closed
  subspace `W` of `L²(K, E)` containing the class of every continuous `ψ : K → E` with
  `ψ(k m) = σ(m)⁻¹ ψ(k)` for `k ∈ K`, `m ∈ K ∩ M` contains the compact picture; its proof
  averages over `K ∩ M` to show that these classes are dense in the compact picture. Take
  `W = P.normalizedInductionSpace σ ν`. It is closed, being a topological closure
  (`Submodule.isClosed_topologicalClosure`), and it contains each such class by
  `toLp_mem_normalizedInductionSpace` (module `InductionSmoothing`): left convolution with a
  smooth bump on `G` turns the extension of `ψ` to `G` into a smooth vector whose restriction is
  uniformly close to `ψ` on `K`.

The second conjunct, a representation `π` of `G` by bounded operators on
`P.normalizedInductionSpace σ ν` that is jointly continuous and extends the left translation
action `P.normalizedInductionTranslation σ ν` on the smooth vectors, is
`ParabolicPair.exists_normalizedInductionRep` (module `InductionRepresentation`).

`normalizedInductionStatement` introduces the universally quantified data and combines the two
results.
