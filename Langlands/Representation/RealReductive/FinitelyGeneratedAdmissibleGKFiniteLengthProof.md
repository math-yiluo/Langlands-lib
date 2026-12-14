# Finite length of finitely generated admissible modules in inner type

`finitelyGeneratedAdmissibleGKFiniteLength` proves
`FinitelyGeneratedAdmissibleGKFiniteLengthStatement`. For a real reductive
group of inner type, every admissible `(𝔤_ℂ, K)`-module `X` finitely
generated over `U(𝔤_ℂ)` satisfies both chain conditions on stable subspaces.
There is no hypothesis on the infinitesimal character.

The proof applies `finitelyGeneratedAdmissibleGKFiniteLengthReduction`,
following Wallach, *Real Reductive Groups I* (1988), Theorem 4.2.1,
printed p. 112. Noetherianity of `U(𝔤_ℂ)` gives the ascending chain
condition and finite generation of every stable subspace.

For the descending chain condition, `minimalParabolicPairExistence`
provides a minimal parabolic pair. Write `𝔫` for its complex nilradical
and `J` for the contravariant Jacquet module of `X`. The reduction sends
each stable subspace `W` to `J ∩ Wᵒ`, the forms in `J` vanishing on `W`.
This reverses inclusions, and strictness follows from three inputs.

* If `W < W'`, the subquotient `W' / W` is nonzero, admissible and
  finitely generated. By `casselmanNilradicalQuotient` its `𝔫`-coinvariants
  are nonzero. A nonzero form on those coinvariants pulls back to a
  nonzero Jacquet form on `W'` vanishing on `W`.
* `osborneFiniteGeneration` gives finite generation of `X` over `U(𝔫)`.
* Under this hypothesis `jacquetModuleExactness` extends the form from
  `W'` to `X` within `J`. The extension belongs to `J ∩ Wᵒ` and lies
  outside `J ∩ (W')ᵒ`.

By `jacquetModuleFiniteLength`, `J` is Lie-stable and its Lie-stable
subspaces satisfy the ascending chain condition. This applies to the
annihilators above, so a descending chain in `X` must stabilize.

For the inputs see Wallach, printed pp. 95–96 (Theorem 3.7.1 and
Corollary 3.7.2), pp. 98–100 (Theorem 3.8.3), and pp. 109–111
(Lemmas 4.1.3–4.1.4 and Theorem 4.1.5).
