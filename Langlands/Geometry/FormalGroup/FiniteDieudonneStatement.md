# Finite contravariant Dieudonné theory

`FiniteDieudonneStatement` asks for a family of finite anti-equivalences,
one family for each prime, over all perfect fields in a fixed universe of
that characteristic. All the comparisons refer to this family. This file
states the assertions and does not prove them.

## Finite objects and exactness

`FinitePGroupScheme p k` uses the p-primary convention of a finite locally
free commutative group scheme killed by some $p^n$, including the trivial
group. This is the exponent description of finite commutative p-groups.
The order formula explicitly requires p-power order. For every base point,
the rank of the affine coordinate algebra must be $p^{\ell_W M(T)}$, where
$W=W(k)$. The length is finite by `FiniteDieudonneModule.finiteLength`.
The source arrows are all group scheme homomorphisms.

`FiniteDieudonneRealization` gives a contravariant bijection of Hom groups
preserving addition, identities and reversed composites. It requires every
finite-length module with the two operators to occur up to isomorphism.
An `AffineFppfShortExact` pair corresponds in both directions to a reversed
pair of linear maps with injective first map, image equal to kernel and
surjective second map. Étaleness is equivalent to bijectivity of $F$.

See Fontaine, *Groupes p-divisibles sur les corps locaux*, III §§1–4,
printed pp. 125–151, especially Theorem 1 on pp. 127–128 and §3,
pp. 139–142, and Demazure, *Lectures on p-divisible groups*, III §§5, 7,
pp. 62–65, 69. The affine fppf formulation expresses the sheaf exactness
of finite groups over a field. In particular a finite faithfully flat
quotient supplies an affine cover by pullback to each affine test.

## Comparisons

* `CompatibleWithBaseChange` asks for a natural isomorphism
  $W(K)\otimes_W M(T)\simeq M(T_K)$ for each perfect extension, with
  both operators respected on $1\otimes x$. `IsBaseChange` specifies these
  conditions on a given identification. `CompatibleWithFrobenius` uses
  this same predicate for the coefficient Frobenius $k\to k$. It asks
  for the map $r:T\to T^{(p)}$ over the base whose first projection is the
  absolute Frobenius. Under this base change identification $M(r)$ takes
  $1\otimes x$ to $Fx$. The left tensor factor uses the twisted Witt scalar
  action. See Fontaine III no. 1.7, pp. 130–131 and Proposition 2.2,
  pp. 134–135 for finite extensions, and Demazure III §7(d), p. 69
  for arbitrary perfect extensions.
* `CompatibleWithDual` includes reversal of finite exact sequences by
  Cartier duality and a natural isomorphism from $M(T^D)$ to
  $\operatorname{Hom}_W(M(T),L/W)$, where $L=\operatorname{Frac}(W)=W[1/p]$
  since $W$ is a DVR with uniformizer $p$. On homomorphisms $u$ the
  operators are $\sigma\circ u\circ V$ and $\sigma^{-1}\circ u\circ F$.
  The formulas use arbitrary representatives of classes of fractions.
  Naturality is precomposition with $M(f)$ for every finite morphism $f$.
  See Fontaine III §5, Propositions 5.2–5.3 and Corollary 2, pp. 155–160,
  and Demazure III §7(e), p. 69. The finite exactness clause makes explicit
  the consequence of exact torsion duality and reflection of exactness.
* `CompatibleWithCotangent` identifies $M(T)/FM(T)$ naturally with
  $I/I^2$ for the counit ideal of the actual Hopf algebra. Pullback is
  induced by the Hopf map. `AffineCotangentComparison` separately asks for
  the natural identification of $I/I^2$ with the sections of the cotangent
  sheaf at the identity, using the base's canonical global sections
  identification. This is the affine description by relative differentials
  pulled back to the augmentation. See Fontaine I §8, pp. 52–55 and III
  Proposition 4.3 and corollaries, pp. 146–148. Naturality on the module
  side expresses that taking the zeroth covector coordinate modulo $I^2$
  commutes with pullback.

Every naturality formula covers arbitrary finite group maps, in particular
both directions of the transition maps when applied to finite levels.
