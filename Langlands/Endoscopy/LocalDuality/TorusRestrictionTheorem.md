# Restriction of local duality to tori

`Langlands.Endoscopy.LocalDuality.torusRestriction` proves
[`TorusRestrictionStatement`](TorusRestriction.md). Let $F$ be a
nonarchimedean local field, $K$ a separable closure, $T$ an $F$-torus, $G$ a
quasi-split $F$-group and $i:T\to G$ any homomorphism. The statement asserts
the torus duality at $T$, the reductive duality at $G$, and
`TorusRestrictionAt`: the restriction of fixed dual points along
$X_*(T_K)\to\pi_1(T)\to\pi_1(G)$ is continuous, injective when $i$ is a
maximal torus inclusion, and induces a unique homomorphism $p$ on component
groups with $e_T(p(c))(x)=e_G(c)(i_*x)$ for the normalized dualities.

The proof is an application of
[`torusRestrictionReduction`](TorusRestrictionProof.md), which proves
`TorusRestrictionReductionStatement`:
$$
\texttt{TorusDualityStatement}\to\texttt{ReductiveDualityStatement}\to
\texttt{TorusFundamentalStatement}\to\texttt{ReductiveInvariant}\to
\texttt{TorusRestrictionStatement}.
$$
The module supplies the four premises from proofs in the Library, all at
the same universe level $u$.

1. `TorusDualityStatement`: [`torusDuality`](TorusDualityProof.md), local
   Tate–Nakayama duality for tori with its naturality.
2. `ReductiveDualityStatement`: [`reductiveDuality`](ReductiveDualityProof.md),
   local duality for quasi-split groups through the algebraic fundamental
   group.
3. `TorusFundamentalStatement`: [`torusFundamental`](TorusFundamentalProof.md),
   the comparison of the cocharacters of a torus with its algebraic
   fundamental group and the factorization law through a maximal torus of
   any presentation.
4. `ReductiveInvariant`: the auxiliary theorem `reductiveInvariant_holds`
   of this module.

## The natural injection

The Library proves `ReductiveInvariantStatement`, the implication from ten
premises to `ReductiveInvariant`, as
[`reductiveInvariant`](ReductiveInvariantProof.md). The theorem
`reductiveInvariant_holds` applies it to the proofs of these premises:
`torusDuality`, `torusFundamental`, `cocenterClasses`,
`localCocycleComparison`, `cocenterH1`, `cocenterInvariant`,
`regularZExtension`, `zExtensionLift`, `zExtensionRefinement` and
`zExtensionClasses`. These are the same ten arguments with which
`reductiveDuality` obtains its natural injection. The result is the natural
injection of the classes of $H^1(F,G)$ with locally constant representatives
into the torsion coinvariants $(\pi_1(G)_\Gamma)_{\mathrm{tors}}$, for every
connected reductive $G$. Its graph is `HasReductiveInvariant`, it is natural
in homomorphisms, and on tori it agrees with the torus class map.

## Axioms

The theorem `torusRestriction` depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
