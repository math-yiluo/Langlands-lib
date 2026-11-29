# The rank of the `ℓ`-adic Tate module of a commutative algebraic group

`Langlands.AbelianScheme.CommutativeChevalleyTateRankStatement` bounds the dimension of the
rational `ℓ`-adic Tate module of a smooth connected commutative algebraic group over an
algebraically closed field by means of a Chevalley decomposition: the dimension is at most
`n + a`, and if it attains this bound then the kernel of the decomposition is a torus. The
module states the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- an algebraically closed field `k` and a prime `ℓ` with `(ℓ : k) ≠ 0`;
- a commutative group scheme `G` over `Spec k` and a natural number `n` such that the
  structure morphism of `G` is `SmoothOfRelativeDimension n` and `QuasiCompact`, and the
  underlying scheme of `G` is connected;
- an abelian scheme `B` over `Spec k` and a natural number `a` with
  `B.HasRelativeDimension a`;
- a homomorphism `q : G ⟶ B.toCommGroupScheme` whose underlying morphism of schemes is
  smooth and surjective, and whose scheme-theoretic kernel `CommGroupScheme.kernel q` has a
  smooth and affine structure morphism and a connected underlying scheme.

These hypotheses on `q` are those produced by `CommutativeChevalleyStatement` (in
`Langlands/AbelianScheme/CommutativeChevalleyStatement.lean`); here `n` and `a` record the
dimensions of `G` and `B`.

Write `V_ℓ(G)` for `GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ`, the
rational `ℓ`-adic Tate module of `G` formed from its points over `Spec k` itself. The
conclusion has three parts:

1. `V_ℓ(G)` is finite dimensional over `ℚ_ℓ`;
2. `Module.finrank ℚ_ℓ V_ℓ(G) ≤ n + a`;
3. if `Module.finrank ℚ_ℓ V_ℓ(G) = n + a`, then `CommGroupScheme.kernel q` is a torus
   (`GroupScheme.IsTorus`, from `Langlands/GroupScheme/Torus/Lattice.lean`: a split torus
   after base change to some field extension of `k`; over the algebraically closed `k` this
   means isomorphic to a power of `G_m`).

## Mathematical content

Write `K` for the kernel of `q`; it is a smooth connected commutative affine group over `k` of
dimension `n - a`. Over an algebraically closed field such a group is the product `T × U` of a
torus `T` of some dimension `μ` and a smooth connected unipotent group `U` of dimension `λ`,
with `μ + λ = n - a`. This is the decomposition of a commutative linear algebraic group into
its semisimple and unipotent parts; the splitting of an extension of a group of
multiplicative type by a unipotent group over an algebraically closed field is Raynaud,
SGA 3 XVII, Théorème 5.1.1 i) a) (registered source `sga3-expose-xvii-gille-polo-2008`,
printed p. 345, PDF p. 21), applied to `K` as an extension of the torus `K / K_u` by its
unipotent part `K_u`; since `K` is commutative, the splitting is a direct product.

On `k`-points `q` gives an exact sequence `0 → K(k) → G(k) → B(k) → 0` (each fibre of
`q` over a `k`-point is a nonempty `k`-scheme of finite type, hence has a `k`-point), and
`K(k) = T(k) × U(k)` is `ℓ`-divisible, so the `ℓ^m`-torsion sequences are exact and the Tate
modules form an exact sequence

`0 → T_ℓ(K) → T_ℓ(G) → T_ℓ(B) → 0`.

Here `T_ℓ(B)` has rank `2a` (Weil), `T_ℓ(T)` has rank `μ`, and `T_ℓ(U) = 0` because
`U(k)` has no `ℓ`-torsion: in characteristic `p > 0` it is killed by a power of `p`, and in
characteristic `0` it is a `ℚ`-vector space (`U` is a vector group). Hence

`dim V_ℓ(G) = μ + 2a = n + a - λ`.

This formula gives the bound `dim V_ℓ(G) ≤ n + a`, and shows that equality forces `λ = 0`,
that is, `K = T` is a torus. (The formula also gives the converse, which the Lean statement
does not record.)

This is the rank count of Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX
(Lecture Notes in Mathematics 288, 1972), in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, 2.1. There `A_o^o` is an
extension (2.1.3) of an abelian variety `B_o` by a smooth connected affine group `L_o`; its
largest subtorus `T_o` lies in `L_o`, and `U_o = L_o / T_o` is unipotent (2.1.2), (2.1.4). The
source then has the exact sequence (2.1.8) `0 → T_ℓ(T_o) → T_ℓ(A_o^o) → T_ℓ(B_o) → 0`, the
notation (2.1.9) `μ = dim T_o`, `λ = dim U_o`, `α = dim B_o`, the relation
`n = μ + λ + α` (2.1.10), and the ranks (2.1.11): `rang T_ℓ(T_o) = μ`,
`rang T_ℓ(B_o) = 2α` and `rang T_ℓ(A_o^o) = μ + 2α`. The source applies this to the identity
component `A_o^o` of the special fibre of a Néron model. The same calculation applies to an
arbitrary smooth connected commutative group with a given Chevalley decomposition and yields
the formula `dim V_ℓ(G) = n + a - λ` above. The Lean proposition does not involve `λ`: it
records only three consequences of this formula, namely that `V_ℓ(G)` is finite dimensional,
the upper bound `n + a`, and the implication from equality to the kernel being a torus.
