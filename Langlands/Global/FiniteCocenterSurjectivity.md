# Surjectivity onto the cocenter at the finite places

`Langlands.Global.FiniteCocenterSurjectivityStatement` is a Prop-valued definition. The module
states it and proves nothing.

## Statement

Let `F : Type` be a number field, `G` and `D` group schemes over `Spec F`, and `d : D ⟶ G` a
homomorphism such that

- `IsConnectedReductive G`: $G$ is a connected reductive group;
- `IsDerivedSubgroup d`: $d$ identifies $D$ with the derived subgroup $G_{\mathrm{der}}$ of $G$;
- `IsSimplyConnected D`: $D$ is semisimple and simply connected.

Let `C` be a group scheme over `Spec F` with `IsTorus C`, and `q : G ⟶ C` a homomorphism with
`RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q`: $q$ is an fppf quotient of $G$ by the
subgroup functor that is the image of $d$, so $C = G/G_{\mathrm{der}}$ is the cocenter of $G$.
Then for every finite place `v : FinitePlace F` the map

```text
G.affinePointsTarget q (placeCompletion F (.inr v)) : G(F_v) → C(F_v)
```

is surjective. Here `FinitePlace F` (module `Langlands.Global.Adelic`) is the type of height-one
primes of the ring of integers of $F$, `placeCompletion F (.inr v)` (module
`Langlands.Global.AdelicGroupLocalPoints`) is the completion $F_v$ as an $F$-algebra, and
`G.affinePointsTarget q R` is the group homomorphism $G(R)\to C(R)$ induced by $q$ on points with
values in an $F$-algebra $R$.

## Mathematical origin

The exact sequence $1\to G_{\mathrm{der}}\to G\to C\to 1$ of algebraic groups over $F_v$ gives the
exact sequence of pointed sets
$$G(F_v)\to C(F_v)\to H^1(F_v, G_{\mathrm{der}}).$$
For a semisimple simply connected group over a nonarchimedean local field the last term is
trivial: Prasad and Raghunathan, *On the Kneser–Tits problem* (1985), §2, printed p. 111
(registered source `prasad-raghunathan-1985-kneser-tits`), recall this vanishing and attribute it
to Kneser in characteristic zero. Hence $G(F_v)\to C(F_v)$ is onto.

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of Theorem 6.6, printed
p. 383 (registered source `kottwitz-1986-elliptic-singular-terms`), uses Kneser's vanishing
theorem at the finite places in Galois-cohomological form. The statement here is derived: it is
the consequence of the vanishing for the points of the cocenter, through the exact sequence
above, in the form needed to factor adelic points of the cocenter
(`Langlands.Global.AdelicCocenterFactorizationStatement`). The Library's Čech form of the vanishing theorem is
`Langlands.GroupScheme.LocalSimplyConnectedCocycleVanishingStatement`, proved as
`Langlands.GroupScheme.localSimplyConnectedCocycleVanishing`.
