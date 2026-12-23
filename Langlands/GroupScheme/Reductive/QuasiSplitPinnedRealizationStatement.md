# Realization of Galois-equivariant based root-datum isomorphisms by quasi-split groups

The module `Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationStatement` states `QuasiSplitPinnedRealizationStatement`: an isomorphism of based root data that commutes with the Galois actions comes from an isomorphism of quasi-split groups over the ground field.

## Setting

Let $k$ be a field and $E$ a separable closure of $k$ (`[IsSepClosure k E]`). Let $G$, $G'$ be affine $k$-group schemes of locally finite type, and let `d : GaloisPinningData k E G`, `d' : GaloisPinningData k E G'` (from `Langlands.GroupScheme.Reductive.StarAction`). So `d` consists of a torus $T$ over $k$ with an inclusion $T\to G$ over $k$ such that $T_E$ is a split maximal torus of the connected reductive group $G_E$, a reduced root datum $R$ of $(G_E,T_E)$ on $X^*(T_E)$ and $X_*(T_E)$, a base $\Delta$ of $R$ and simple-root vectors. `d.galoisAction` is the ordinary action of $\mathrm{Gal}(E/k)$ on $R$, through its action on the characters and cocharacters of the $k$-torus $T$.

## Statement

Assume:

1. the Galois action on $R$ preserves the base: `d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut` for every $\sigma$;
2. `f : RootPairing.Equiv R R'` is an isomorphism of root data that carries $\Delta$ onto $\Delta'$ (`a ∈ base.support ↔ f.indexEquiv a ∈ base'.support`);
3. `f` intertwines the Galois actions: $f\circ\sigma_R=\sigma_{R'}\circ f$ for every $\sigma$ (written with `RootPairing.Equiv.comp`).

Then there are an isomorphism `e : G ≅ G'` of $k$-group schemes and an isomorphism `τ : T ≅ T'` of $k$-tori with

* `d.inclusion ≫ e.hom = CommGroupScheme.groupHom τ.hom ≫ d'.inclusion`, i.e. $e$ restricts to $\tau$ on $T$;
* the map of $\tau_E$ on cocharacter lattices equals `f.coweightEquiv.symm`. As in `PinnedIsomorphismStatement`, the coweight map of a `RootPairing.Equiv` is contravariant, so this says that $e$ induces $f$ on root data.

Hypothesis 1 says that $G$ is quasi-split and $T$ is a maximal torus of a Borel $k$-subgroup: the Borel subgroup of $G_E$ containing $T_E$ that corresponds to $\Delta$ is Galois stable, hence defined over $k$. By hypotheses 2 and 3 the Galois action on $R'$ also preserves $\Delta'$, so the same holds for $G'$ and $T'$.

## Mathematical origin

This is the realization part of the classification of quasi-split groups by based root data with Galois action (Conrad, *Reductive group schemes* (2014), Theorem 7.1.9(3), p. 245, and Proposition 7.2.11 with its proof, p. 258, where a quasi-split form is obtained by twisting a pinned split group by a cocycle valued in the automorphisms preserving the pinning). The argument:

* Because the Galois action preserves $\Delta$, the semilinear Galois action on the Lie algebra of $G_E$ permutes the simple root spaces. For each Galois orbit of simple roots choose, by Hilbert's Theorem 90 for the stabilizer of one root $\alpha$ acting on the line $\mathfrak g_\alpha$, a nonzero vector fixed by that stabilizer, and transport it along the orbit. This gives a Galois-stable pinning of $(G_E,T_E,\Delta)$; likewise for $G'$.
* By the isomorphism theorem for pinned split reductive groups (Conrad, Theorem 7.1.9(3); in the Library, `PinnedIsomorphismStatement`), there is a unique pinned isomorphism $\varphi:G_E\to G'_E$ inducing $f$. For $\sigma\in\mathrm{Gal}(E/k)$, ${}^\sigma\varphi$ is again a pinned isomorphism for these Galois-stable pinnings, and it induces $\sigma f\sigma^{-1}=f$, so ${}^\sigma\varphi=\varphi$.
* Galois descent for affine schemes of finite type turns $\varphi$ into a $k$-isomorphism $e$. Its restriction to $T_E$ is a Galois-equivariant isomorphism of split tori, which descends to $\tau$.

The module states the theorem and does not prove it.
