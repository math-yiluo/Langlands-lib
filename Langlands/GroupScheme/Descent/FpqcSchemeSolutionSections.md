# Descent of compatible sections through an fpqc cover

Let `D : Datum p G` be a Čech datum of group schemes over an fpqc morphism `p : S ⟶ B`,
and let `s : SchemeSolution D` be a solution for its underlying scheme. For a test scheme
`U` over `B`, `fpqcSectionDesc` descends an `S`-morphism from the pullback of `U` to `G`
that belongs to `sectionSubgroup D U`. This subgroup imposes compatibility with transport
by `D` on all test schemes.

After composition with the quotient projection of `s`, compatibility with transport implies
agreement on the kernel pair of the fpqc projection from the pullback of `U` to `U`. The
projection is an effective epimorphism. Its factorization supplies the descended map and
detects commutativity with the structure morphism of `U`. The quotient pullback square
recovers the given section, and faithful pullback gives uniqueness. `fpqcSectionEquiv`
packages the resulting bijection between sections of the quotient and compatible sections
on the cover.

This is the morphism descent step of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
§6.1 Theorem 6(a), printed pp. 135–136, used for group schemes in §6.5, printed p. 156.
The literature ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the retained file
SHA-256 is `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
