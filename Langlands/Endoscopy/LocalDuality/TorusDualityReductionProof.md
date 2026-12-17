# Local torus duality from a splitting field and cup descent

`Langlands.Endoscopy.LocalDuality.torusDualityReduction` proves
[`TorusDualityReductionStatement`](TorusDuality.md). The three hypotheses
are [finite torus duality](FiniteTorus.md), [descent of cup values](TorusCup.md)
and [duality for components](Components.md). The conclusion includes the
torus duality used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§1.6, equation (1.6.3), pp. 15–16, and gives naturality for all morphisms
of tori. The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## The class map and the character isomorphism

Fix a nonarchimedean local field $F$, a separable closure $K$ with Galois
group $\Gamma$, and an $F$-torus $T$. Write $D=X_*(T_K)$,
$A=(D_\Gamma)_{\mathrm{tors}}$, $H=H^1(F,T)$ and
$C=\pi_0(\widehat T^\Gamma)$. For a fixed dual point $\kappa$, let
$\bar\kappa$ denote its restriction to $A$ after descent to coinvariants.

In `dualityAt_of_splitting`, `torusFiniteGaloisSplitting` gives a finite
Galois splitting field $E/F$. `IsSepClosed.lift` embeds it into $K$ over
$F$. Splitting passes up this tower, so the geometric cocharacter lattice
$D$ is finitely generated. `FiniteTorusDuality` applied over $E$ gives
finiteness of $H$ and an isomorphism $d\colon H\simeq A$. For every
$\kappa$ and $y\in H$, the value $\bar\kappa(d(y))$ has a cup computation
over $E$, hence satisfies `HasTorusValue`.

For the converse, `torusH1Map_id` checks on a cocycle representative that
the identity morphism induces the identity on $H$. Its pullback also fixes
$\kappa$, since base change preserves the identity. Applying
`TorusCupDescentStatement` to this morphism in `torusValue_unique` shows
that any two computations for the same $\kappa,y$ agree. Thus
`HasTorusValue` holds exactly for $v=\bar\kappa(d(y))$, as required by
`IsTorusClassMap`.

`ComponentDualityStatement` gives finiteness of $A$ and $C$ and an
isomorphism $r\colon C\simeq\operatorname{Hom}(A,\mathbb C^\times)$
with $r([\kappa])=\bar\kappa$. Since both $r$ and the component projection
are surjective, every character of $A$ occurs as $\bar\kappa$. Any other
class map satisfying the same characterization therefore agrees with $d$
after evaluation by every character. The complex characters separate
points of the finite abelian group $A$ by `CommGroup.forall_apply_eq_apply_iff`,
so the two class maps agree.

Precomposition with $d$ gives the isomorphism $e$ defined by
$e(c)(y)=r(c)(d(y))$. On $c=[\kappa]$ the characterization of $d$ gives
`IsTorusDuality` for $e$. Every component has such a representative, so
this equation determines every value of every character $e(c)$ and hence
$e$ itself.

## Naturality

For $f\colon T\to U$, let $f_*$ be `torusH1Map F K f`. The proof
`naturality_of_descent` constructs a homomorphism on components by
transporting precomposition along the two character isomorphisms,
$$
 p(c)=e_T^{-1}\bigl(e_U(c)\circ f_*\bigr).
$$
Given $\kappa_U\in\widehat U^\Gamma$, `exists_dualPullback` precomposes it
with $x\mapsto f_K\circ x$ on geometric cocharacters. The lemma
`cocharacterLattice.galoisRepresentation_postcompose` shows that this map
is equivariant, so the resulting $\kappa$ lies in $\widehat T^\Gamma$.
Cup descent for $f$ compares the two realized values and gives
$$
 e_T([\kappa])(y)=e_U([\kappa_U])(f_*y)
$$
for every $y$. Injectivity of $e_T$ now gives $p([\kappa_U])=[\kappa]$.
Uniqueness of $e_T$ and $e_U$ makes the precomposition identity valid
for every pair satisfying `IsTorusDuality`. Conversely, applying that
identity to the chosen pair determines $p(c)$ for each $c$, proving
uniqueness of the homomorphism.
