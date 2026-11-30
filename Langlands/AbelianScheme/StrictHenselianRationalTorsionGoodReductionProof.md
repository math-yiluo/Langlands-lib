# Good reduction from rational prime-power torsion on a strict trait

`Langlands.AbelianScheme.strictHenselianRationalTorsionGoodReduction` proves
`StrictHenselianRationalTorsionGoodReductionStatement` in every universe. Let `V`
be a discrete valuation ring with fraction field `K`, `B` an abelian variety over `K`
with Néron model `N`, and `ℓ` a prime invertible in `V`. Let `W` be a strictly
Henselian discrete valuation ring over `V` with the same uniformizer and separable
residue extension, with fraction field `L` over `K`. If every `ℓ`-power torsion point
of `B_L` with values in an algebraic closure of `L` is rational over `L`, then `N` is
proper with geometrically connected fibres.

The theorem applies
`strictHenselianRationalTorsionGoodReduction_of_commutativeChevalley` to
`commutativeChevalley`, the Library's proof of `CommutativeChevalleyStatement`:
every smooth quasi-compact connected commutative group over an algebraically
closed field is an extension of an abelian variety by a smooth connected affine
group.

## The reduction to Chevalley's theorem

`strictHenselianRationalTorsionGoodReduction_of_commutativeChevalley` derives
`StrictHenselianRationalTorsionGoodReductionStatement` from
`CommutativeChevalleyStatement` in the same universe. The given equality
of composite ring maps installs the two algebra towers into `L`. These
identify the actual generic points under restriction from `W` and from `K`.

The abelian generic fibre has constant smooth relative dimension `g`.
`NeronModel.smoothOfRelativeDimension` and smooth base change give the
same dimension on the geometric special fibre. Extension of the generic
abelian scheme to `L` preserves dimension. At each level `n = ℓ ^ ν`,
`geometricTorsionRank` counts its geometric torsion as `n ^ (2 * g)`.
`nonempty_geometricTorsion_specialization` injects that torsion into the
corresponding finite level of the actual geometric special fibre, using
rationality over `L` and the uniformizer and separable residue hypotheses
on `W`.

`exists_proper_identity_of_primePowerTorsion` uses the Chevalley quotient
and the growth bound to show that the geometric special identity component
is proper. The Library theorem `abelianReduction` then gives properness of the
Néron model and geometric connectedness of its fibres.

## Source

This is the implication (c) ⇒ (b) through (a) of Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §7.4, Theorem 5 and proof, printed pp. 183–184
(PDF pp. 190–191). The registered source is
`bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
