# Renard VI.7.1, Proposition: the cuspidal support map is surjective with finite fibres

This module proves the Proposition of Renard VI.7.1 (David Renard, *Représentations des groupes
réductifs p-adiques*, French version dated 9 July 2026, VI.7.1, printed p.180 / PDF p.186) in
the standard-family framework:

* `Langlands.CuspidalSupport.bernsteinCuspidalSupportFiniteFibre :
  BernsteinCuspidalSupportFiniteFibreStatement.{uF, uV}`.

The statement (module `BernsteinCuspidalDataVarietyStatements`) says: for every cuspidal datum
`a : BernsteinCuspidalDatum.{uF, max uF uV} i ν family` of a standard family,

* (surjectivity) some `π : SmoothRep.{0, uF, max uF uV} ℂ G(F)` satisfies
  `IsBernsteinCuspidalSupport a π`, that is, `π` is irreducible and a subquotient of the
  normalized induction `bernsteinInduction a`;
* (finite fibres) there are finitely many representations `π₀ k`, `k : Fin n`, such that every
  `π` with `IsBernsteinCuspidalSupport b π` for a datum `b` associated to `a`
  (`AreBernsteinCuspidalDataAssociated a b`) is isomorphic to some `π₀ k`.

The theorem keeps the universe parameters `uF uV` of the statement and adds no hypothesis.

## Proof

The proof is one application:

```
bernsteinCuspidalSupportFiniteFibre_of_inductionBounds
  bernsteinSupercuspidalInductionBounds.{uF, max uF uV}
```

* `bernsteinCuspidalSupportFiniteFibre_of_inductionBounds` (module
  `BernsteinCuspidalSupportFiniteFibreReduction`) derives
  `BernsteinCuspidalSupportFiniteFibreStatement.{uF, uV}` from
  `BernsteinSupercuspidalInductionBoundsStatement.{uF, max uF uV}`. Surjectivity holds without
  the hypothesis: the induction of a cuspidal datum is nonzero, so it has an irreducible
  subquotient. For finite fibres, only finitely many inductions occur up to isomorphism among
  the data associated to `a` (finiteness of normalizer representatives of a standard Levi and
  finiteness of the set of standard Levis), and the hypothesis gives each induction a
  composition series, so each has finitely many irreducible subquotients up to isomorphism.
* `bernsteinSupercuspidalInductionBounds : BernsteinSupercuspidalInductionBoundsStatement.{uF, uV}`
  (module `BernsteinSupercuspidalInductionBoundsProof`, Renard VI.5.4) is universe-polymorphic;
  it is used at the carrier universe `max uF uV`, which is the universe of the cuspidal data
  quantified in the target statement. Only its first conjunct, a composition series of
  `bernsteinInduction a` of length at most `l(M)`, enters the reduction, and only through the
  existence of the series.

Renard's own proof of finite fibres goes through Frobenius reciprocity and the finite length of
`i_P^G(ρ)` (Lemma VI.6.2); the route used here, described in
`BernsteinCuspidalSupportFiniteFibreReduction.md`, replaces Frobenius reciprocity by the
subquotient formulation of the statement and uses the finite-length bound of VI.5.4.
