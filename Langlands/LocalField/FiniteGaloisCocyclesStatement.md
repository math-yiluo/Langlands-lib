# Bounded descent and finiteness of finite-valued Galois cocycles

Write \(\Gamma=\operatorname{Gal}(K/F)\) and let \(W\) be a finite group, possibly
noncommutative. A left action by automorphisms is a homomorphism
\(a:\Gamma\to\operatorname{Aut}(W)\). We count functions \(c:\Gamma\to W\) satisfying
\[
  c(\sigma\tau)=c(\sigma)\,a(\sigma)(c(\tau)).
\]
In particular two different functions count separately even when cohomologous.

`Langlands.LocalField.FiniteGaloisCocyclesStatement.{u,v,w}` combines three
propositions. The universes of \(F,K,W\) are independent, in that order.

* `GaloisCocycleBoundStatement` applies to **any Galois extension** \(K/F\).
  Suppose each of \(a,c\) is trivial on the fixing subgroup of a finite
  intermediate field. The two fields can differ and need not be normal.
  There is a finite Galois intermediate field \(E/F\) with
  \[
    [E:F]\le |W|\,|\operatorname{Aut}(W)|,\qquad
    \operatorname{Gal}(K/E)=\{\sigma:c(\sigma)=1,\ a(\sigma)=1\}.
  \]
  There is an action \(b\) of \(\operatorname{Gal}(E/F)\) on \(W\) and a
  cocycle \(d\) for that action which recover \(a,c\) on composition with
  restriction. The field can depend on the pair. The bound depends only on
  the coefficient group.
* `FiniteFixingGaloisCocyclesStatement` takes \(F\) to be a characteristic-zero
  nonarchimedean local field and \(K\) any algebraic closure of \(F\). Fix
  an action trivial on the fixing subgroup of a finite intermediate field.
  The set of cocycles with the same kind of triviality condition is finite,
  allowing the witness field to vary with the cocycle.
* `FiniteContinuousGaloisCocyclesStatement` takes the same local field and
  algebraic closure, with the Krull topology on \(\Gamma\) and the discrete
  topology on \(W\). For an action with continuous orbit maps the set of
  continuous cocycles is finite. Orbit continuity is equivalent to joint
  continuity here, since the slices \(\Gamma\times\{x\}\) are open and cover
  the product. Each finiteness assertion uses `Set.Finite`, so subsets of
  realized cocycles can serve directly as finite index sets.

## Sources and derivation

Jean-Pierre Serre, *Galois Cohomology*, corrected second printing (2002),
`serre-1997-galois-cohomology`, SHA-256
`343aafc5fe7ebb6605effc6f6e09338f622bb977325e8cdd166152cbd6eb7cf2`.
Chapter I §5.1, pp. 45–46 (PDF pp. 53–54), gives the convention for
\(Z^1\) and the semidirect product lifting in Exercise 1. Chapter III §4.1,
Proposition 8, p. 142 (PDF p. 148), deduces finiteness of \(H^1\) for
finite groups with action from finiteness of open subgroups of each index.
Section 4.2, example (d), pp. 143–144 (PDF pp. 149–150), treats the local
fields in question. Counting actual cocycles refines the conclusion of
Proposition 8. The explicit bound comes from sending the second coordinate
of the lift through the action homomorphism, giving a map into
\(W\rtimes\operatorname{Aut}(W)\). The fixed field of its open kernel has
degree bounded by the order of this finite group. The Library theorem
`Langlands.LocalField.finiteSubextensionsBoundedDegree` then bounds the
possibilities to finitely many fields, each allowing only finitely many maps.

David Renard, *Représentations des groupes réductifs p-adiques*, 9 July 2026,
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`,
§V.2.1, p. 104 (PDF p. 110), states finiteness of rational conjugacy classes
of maximal tori in characteristic zero. That assertion motivates taking
\(W\) to be a Weyl group. The propositions here concern only the finite
coefficient group and its cocycles.
