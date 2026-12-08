# Cartan subgroups of a linear real reductive group with connected real points

Module `Langlands.Representation.RealReductive.CartanSubgroupStatement`, namespace
`Langlands.RealReductive`. Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group
(module `Langlands.Representation.RealReductive.Basic`) with Lie algebra `𝔤 = R.lieAlgebra`,
exponential `R.exp`, the space `𝔭 = R.pSpace` of the `X` with `X† = X`, the maximal compact
subgroup `K = R.maximalCompact` and the group `⁰G = R.zeroGroup`. The module uses the
Cartan subalgebras, Cartan subgroups `H = R.cartanSubgroup 𝔥 ≤ ⁰G`, θ-stability and Weyl
groups `W(⁰G, H) = R.cartanWeylGroup 𝔥` of the module
`Langlands.Representation.RealReductive.Cartan`, the adjoint representation `R.adjoint` and
the hypothesis `R.IsConnectedRealPoints` of the module
`Langlands.Representation.RealReductive.InnerType`, the regular elements `R.IsRegular` (the
nonvanishing of the Weyl discriminant `R.weylDiscriminant`) of the module
`Langlands.Representation.RealReductive.Regular`, and the Borel measurable structure on `⁰G`
of the module `Langlands.Representation.RealReductive.OrbitalIntegral`.

The proposition `CartanSubgroupStatement` is the item S14.1 of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP14). The module
states it and does not prove it.

## Definitions

The module makes three definitions in the namespace `RealReductiveGroup`, used in the
statement:

- `R.fixedSubalgebra g : LieSubalgebra ℝ R.lieAlgebra`, for `g : G`, is
  `𝔤^g = {X ∈ 𝔤 : Ad(g)X = X}`. It is closed under the bracket because `Ad(g)` preserves it
  (`R.adjoint_lie`). `R.mem_fixedSubalgebra` unfolds membership.
- `R.conjSubalgebra g 𝔥 : LieSubalgebra ℝ R.lieAlgebra` is `Ad(g)𝔥`, the image of `𝔥` under
  the Lie algebra automorphism `R.adjointLie g`.
- `R.cartanCompactPart 𝔥 : Subgroup R.zeroGroup` is `T = H ∩ K`, the elements of the Cartan
  subgroup `H` that lie in `K` (`R.maximalCompact.subgroupOf R.zeroGroup`).

## The statement

`CartanSubgroupStatement : Prop` says: for all universes and every
`R : RealReductiveGroup 𝔸 G` with `R.IsConnectedRealPoints`,

- **(a)** every Cartan subalgebra `𝔥` of `𝔤` has a θ-stable conjugate
  `R.conjSubalgebra g 𝔥` with `g ∈ ⁰G`, and there is a finite set `S` of Cartan
  subalgebras such that every Cartan subalgebra is `Ad(g)`-conjugate, for some `g ∈ ⁰G`, to
  a member of `S`: there are finitely many `Ad(⁰G)`-conjugacy classes;
- **(b)** for every θ-stable Cartan subalgebra `𝔥`, with `𝔞 = 𝔥 ∩ 𝔭`:
  - `H` is commutative;
  - `T = H ∩ K` is compact;
  - the set `V = {X ∈ 𝔥 ∩ 𝔭 : exp(tX) ∈ ⁰G for all t ∈ ℝ}` is (the carrier of) a linear
    subspace of `𝔤`, and there is a homeomorphism `e : T × V ≃ₜ H` with
    `e(t, X) = t · exp X`;
- **(c)**
  - the set of regular `γ ∈ ⁰G` is open in `⁰G`;
  - for every Haar measure `μ` on `⁰G`, `μ`-almost every element of `⁰G` is regular;
  - for every regular `γ ∈ ⁰G`: `𝔤^γ` is a Cartan subalgebra; `γ` lies in its Cartan
    subgroup `H_γ = R.cartanSubgroup (R.fixedSubalgebra γ)`; every Cartan subgroup of a
    Cartan subalgebra that contains `γ` equals `H_γ`; `H_γ` lies in the centralizer
    `Z_{⁰G}(γ) = Subgroup.centralizer {γ}`, and its index there is finite
    (`relIndex ≠ 0`);
- **(d)** `W(⁰G, H)` is finite for every Cartan subalgebra `𝔥`.

### Reading of the encoding

- In (b), `V` is the space `𝔞 ∩ ⁰𝔤` of the design note, `⁰𝔤` the Lie algebra of `⁰G`: an
  `X ∈ 𝔤` lies in `⁰𝔤` exactly when `exp(tX) ∈ ⁰G` for all real `t`. The statement asserts
  that the set defined by this condition is the carrier of a real linear subspace `V`. The
  homeomorphism gives `H = T A_H` with
  `A_H = exp V`, and `X ↦ exp X` is a homeomorphism of the vector space `V` onto `A_H`.
  Since `𝔞` is abelian, `exp` is additive on `V`, so `A_H` is a vector group and `e` is an
  isomorphism of topological groups because `H` is commutative.
- In (c), "exactly one Cartan subgroup" is split into existence (`γ ∈ H_γ`, with `𝔤^γ` a
  Cartan subalgebra) and uniqueness among the Cartan subgroups of Cartan subalgebras. The
  finite index is stated with Mathlib's `Subgroup.relIndex`, which is `0` exactly for an
  infinite index.
- In (d) every Cartan subalgebra is allowed, not only θ-stable ones; by (a) the two
  versions are equivalent, since conjugate Cartan subalgebras have isomorphic Weyl groups.

## Sources and comparison

- Wallach, *Real Reductive Groups I* (1988), §2.3, printed pp. 56–59: Cartan subalgebras
  of `𝔤` (2.3.1, p. 56, through `𝔤_ℂ`); every Cartan subalgebra is `Int(𝔤)`-conjugate to a
  θ-stable one (Lemma 2.3.3, p. 57; `Int(𝔤) = Ad(G⁰)` is contained in `Ad(⁰G)`); every
  Cartan subalgebra is `Int(𝔤)`-conjugate to `𝔥_F = 𝔱_F + 𝔞_F` for one of the finitely many
  standard cuspidal parabolic pairs `(P_F, A_F)` (Proposition 2.3.5, p. 59), which gives the
  finiteness in (a); the Cartan subgroup `C_G(𝔥)` (2.3.6, p. 59); 2.4.3, p. 62, for the
  Weyl groups `W(G, H_j)`. Wallach works with the whole group of his class and its
  Cartan subgroups `C_G(𝔥)`; the statement uses `⁰G` and `H = C_{⁰G}(𝔥)`, as the design
  note does for all of WP14.
- Wallach 1988, 2.4.4, printed p. 63: with `det(tI − (Ad g − I)) = Σ_j t^j d_j(g)` and
  `d = d_ℓ`, `ℓ = rank 𝔤_ℂ`, the set `G' = {g : d(g) ≠ 0}` is open and dense with
  complement of measure zero. This is the convention of `R.weylDiscriminant` and gives the
  first two clauses of (c).
- Knapp, *Representation Theory of Semisimple Groups* (1986), §V.4, for a linear connected
  semisimple group `G` (the setting of the chapter). The paragraph before Theorem 5.22,
  printed p. 130, calls `x` regular if the characteristic polynomial of `Ad(x)` has `1` as
  a root of multiplicity exactly the rank, and states that the regular set is open with
  complement of Haar measure zero. Theorem 5.22, printed pp. 130–131, gives finitely many
  conjugacy classes of θ-stable Cartan subalgebras (the finiteness in (a)), abelian
  Cartan subgroups (5.22(c), the first clause of (b)), and in 5.22(d) that every regular
  element is conjugate into the regular set of exactly one representative `H_i`, a
  statement about conjugacy classes. The equality of Cartan subgroups in (c) is the
  stronger statement derived below. The concluding remarks, printed p. 132, extend these
  results to linear connected reductive groups.
- The definition of a Cartan subalgebra is Mathlib's (nilpotent and self-normalizing,
  `LieSubalgebra.IsCartanSubalgebra`). A real subalgebra is nilpotent and self-normalizing
  exactly when its complexification is, so these are the Cartan subalgebras of Wallach
  2.3.1.

### Scope

The statement assumes connected real points (`R.IsConnectedRealPoints`), the scope that
the design note fixes for WP14. Under inner type alone a Cartan subgroup need not be
abelian (the design note's examples: `U(1)Q₈` inside `U(2)`, and `SL(2, ℝ) × Q₈` with
Cartan subgroup `SO(2) × Q₈`), so (b) and (c) can fail.

### Why (c) holds

The design note derives (c) as follows. Write `G = 𝐆(ℝ)` with `𝐆` connected reductive,
and let `s` be the semisimple part of a regular `γ`. The generalized `1`-eigenspace of
`Ad(γ)` is the Lie algebra of `Z_𝐆(s)`, so `Z_𝐆(s)⁰` has dimension the rank and is a
maximal torus `𝐓`. The unipotent part of `γ` lies in `Z_𝐆(s)⁰ = 𝐓` and is therefore `1`,
so `γ = s`. Then `H_γ = 𝐓(ℝ) ∩ ⁰G`, since `Z_𝐆(Lie 𝐓) = 𝐓`, and `Z_{⁰G}(γ)/H_γ` embeds
in the finite group `(Z_𝐆(γ)/𝐓)(ℝ)`.

The uniqueness clause follows from the definition of the Cartan subgroup. If `γ` lies in
the Cartan subgroup `R.cartanSubgroup 𝔥` of a Cartan subalgebra `𝔥`, then `Ad(γ)` fixes
every element of `𝔥`, so `𝔥 ⊆ 𝔤^γ`. The fixed subalgebra `𝔤^γ` lies in the generalized
`1`-eigenspace of `Ad(γ)`, which has dimension the rank because `γ` is regular, and every
Cartan subalgebra has dimension the rank. Hence `𝔥 = 𝔤^γ`, and the two Cartan subgroups
coincide.
