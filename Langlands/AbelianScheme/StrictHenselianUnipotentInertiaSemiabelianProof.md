# The Galois criterion for unipotent inertia over a strictly Henselian trait

Module `Langlands.AbelianScheme.StrictHenselianUnipotentInertiaSemiabelianProof`.
The theorem `Langlands.AbelianScheme.strictHenselianUnipotentInertiaSemiabelian`
proves `Langlands.AbelianScheme.StrictHenselianUnipotentInertiaSemiabelianStatement`
in every universe `u`. Let `W` be a strictly Henselian discrete valuation
ring with fraction field `L`, `A` an abelian variety over `L` with Néron
model `N` over `W`, and `ℓ` a prime invertible in `W`. If every element of
the finite étale fundamental group of `Spec L` acts unipotently on the
rational `ℓ`-adic Tate module of `A`, then `N` has geometric semiabelian
reduction: the identity component of its geometric special fibre is an
extension of an abelian variety by a split torus. The exact quantifiers are
those of
[the statement module](StrictHenselianUnipotentInertiaSemiabelianStatement.md).

## Implemented proof

The proof is one application of
`strictHenselianUnipotentInertiaSemiabelianJacobianReduction`
([the reduction](StrictHenselianUnipotentInertiaSemiabelianJacobianReduction.md)),
which proves the implication

```text
JacobianQuotientStatement.{u} →
  SurjectiveHomQuasiSectionStatement.{u} →
    JacobianPotentialSemiabelianStatement.{u} →
      StrictHenselianUnipotentInertiaIsogenyFactorStatement.{u} →
        StrictHenselianUnipotentInertiaSemiabelianStatement.{u}
```

to four theorems, in this order:

- `jacobianQuotient` (`Langlands/AbelianScheme/JacobianQuotient.lean`):
  every abelian variety over an infinite field is the image of a surjective
  homomorphism from the Jacobian of a smooth proper geometrically connected
  curve;
- `surjectiveHomQuasiSection`
  (`Langlands/AbelianScheme/SurjectiveHomQuasiSectionProof.lean`): a
  surjective homomorphism `f : J ⟶ A` of abelian varieties over a field has
  a quasi-section `i` with `i ≫ f = n • 𝟙 A` for some positive integer `n`;
- `jacobianPotentialSemiabelian`
  ([JacobianPotentialSemiabelianProof.md](JacobianPotentialSemiabelianProof.md)):
  the Jacobian of a smooth proper curve over the fraction field of a
  discrete valuation ring acquires semiabelian Néron reduction over a finite
  separable extension;
- `strictHenselianUnipotentInertiaIsogenyFactor`
  (`Langlands/AbelianScheme/StrictHenselianUnipotentInertiaIsogenyFactorProof.lean`):
  under unipotent inertia, semiabelian reduction of the Jacobian over a
  discrete valuation ring of the extension field dominating `W` descends to
  the Néron model of the isogeny factor `A` over `W`.

The reduction combines them as follows. The field `L` is infinite, so `A`
is a quotient `f : J ⟶ A` of a Jacobian, and `f` has a quasi-section. The
Jacobian acquires semiabelian reduction over every admissible discrete
valuation ring of a finite separable extension `L'` of `L`; a discrete
valuation ring of `L'` dominating `W` exists and is admissible, and the
descent statement applied to `J`, `f`, the quasi-section and that ring
gives geometric semiabelian reduction of `N`.

## Relation to the sources

This is the implication (vi) ⇒ (i) of Grothendieck, *Modèles de Néron et
monodromie*, SGA 7 I, Exposé IX (Lecture Notes in Mathematics 288, 1972,
pp. 313–523, registered as `grothendieck-1972-sga7-i-printed-scan`),
Corollaire 3.8 (printed p. 353). Grothendieck derives it from Corollaire 3.7
(printed pp. 352–353) and Proposition 3.5 (printed p. 350), the Galois
criterion of semistable reduction: the inertia action on the Tate module is
unipotent of echelon 2, inertia being taken after henselization. The proof
of Proposition 3.5 uses the orthogonality theorem, Theorem 2.4 (printed
p. 338). Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered
as `bosch-lutkebohmert-raynaud-1990-neron-models`, §7.4, Theorem 6 (printed
p. 184), state the criterion in the form of a submodule of the Tate module
stable under inertia, with inertia acting trivially on the submodule and on
the quotient, and refer to SGA 7 IX 3.5 for its proof.

The Lean proof does not go through the Galois criterion. It follows the
route of the same §7.4, discussion after Theorem 1 (printed pp. 181–182),
where a general abelian variety is a quotient of a product of Jacobians and
Jacobians acquire semiabelian reduction. The Lean proof uses instead a
single Jacobian: every abelian variety over an infinite field is a quotient
of one Jacobian variety (Milne, *Jacobian Varieties*, registered as
`milne-jacobian-varieties-1986-author-2021`, Theorem 10.1, PDF p. 33). The
descent from the extension field to `L` is supplied by the isogeny-factor
statement.
