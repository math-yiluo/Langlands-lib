# Normalized parabolic restriction preserves finite length (Renard VI.6.4): proof

`leviJacquetFiniteLength`, in namespace `Langlands.Aubert.General.RepresentedParabolic`,
proves the proposition `LeviJacquetFiniteLengthStatement.{u, v}` (module
`Exponents/LeviJacquetFiniteLengthStatement`). It has no hypotheses, and the field universe
`u` and the representation-carrier universe `v` are independent.

The setting is a connected reductive group `G` over a nonarchimedean local field `F` of any
characteristic. `G(F)` carries the canonical rational-point topology and the retained
local-compactness and nonarchimedean-group instances. Let `p : P ⟶ G` be an actual rational
parabolic with rational Levi `l : M ⟶ P`, matching geometric unipotent radical `r` and
multiplication isomorphism `hmul`, and give `M(F)` the topology `leviPointTopology l hl`.
Then the normalized Jacquet functor `leviJacquetFunctor p l r hp hr hl hmul` sends every
smooth representation of `G(F)` of finite length (`SmoothRep.HasFiniteLength`) to a smooth
representation of `M(F)` of finite length.

The statement assumes no standardness, admissibility, unimodularity,
presentation-existence, quotient-compactness, Jacquet-admissibility, geometric-lemma or
Weyl-group hypothesis. Finite length means composition length over the complex group
algebras of `G(F)` and `M(F)`, respectively.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026 (`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`), VI.6.4, printed
p.179 / PDF p.185. Renard combines Howe's theorem VI.6.3 (finite length is equivalent to
finite type and admissibility), Theorem VI.1.3 (`r_P^G` preserves finite type) and
Corollary VI.6.1 (`r_P^G` preserves admissibility).

## Implemented proof

The theorem applies the conditional assembly `leviJacquetFiniteLength_reduction`
(module `Exponents/LeviJacquetFiniteLengthReduction`) to four unconditional
proofs:

| Premise | Proof | Module |
| --- | --- | --- |
| `RationalPointsFiniteLengthAdmissibleStatement` (VI.6.3, finite length ⇒ admissible) | `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible` | `Aubert/General/RationalFiniteLengthAdmissibleProof` |
| `SmoothRep.RationalPointsFinitelyGeneratedAdmissibleFiniteLengthStatement` (VI.6.3, finite type and admissible ⇒ finite length) | `Langlands.SmoothRep.rationalPointsFinitelyGeneratedAdmissibleFiniteLength` | `Smooth/Admissibility/HoweProof` |
| `LeviJacquetFiniteTypeStatement` (VI.1.3) | `leviJacquetFiniteType` | `Exponents/LeviJacquetFiniteTypeProof` |
| `ArbitraryParabolicJacquetAdmissibilityStatement` (VI.6.1, Corollary) | `arbitraryParabolicJacquetAdmissibility` | `Exponents/ArbitraryParabolicJacquetAdmissibilityProof` |

Inside the imported assembly, for a finite-length smooth `π` of `G(F)`:

1. Finite length gives a Noetherian, hence finitely generated, group-algebra module
   (`isFiniteLength_iff_isNoetherian_isArtinian`), and the first premise gives
   admissibility of `π`.
2. The third premise gives finite generation of the normalized Jacquet module
   `r_P^G π` over the group algebra of `M(F)`.
3. The fourth premise gives admissibility of the Jacquet module on the literal Levi image
   `pointImage (l ≫ p)`; `isAdmissible_comp_continuousMulEquiv` transports it along the
   topological group isomorphism `leviPointsEquiv p l hp hl` to `M(F)` with its canonical
   topology.
4. The second premise (Howe's theorem), applied to the connected reductive group `M`, whose
   canonical point topology is the installed `leviPointTopology l hl`, gives finite length
   of `r_P^G π`.

This module adds only the composition of the assembly with the four proofs. The theorem
uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
