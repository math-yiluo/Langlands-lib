# The Langlands decomposition for groups of inner type: proof

This module proves `LanglandsDecompositionStatement.{u, v}` as the theorem
`Langlands.RealReductive.langlandsDecomposition`. For a linear real reductive
group `R` of inner type and a parabolic pair `P` with split part `𝔞`, it gives

1. `P.inductionSubgroup = P.parabolicSubgroup` (`P_A = P`);
2. `P.leviSubgroup = P ∩ θ(P)`, with `θ = R.cartan` (`Z_G(A) = P ∩ θ(P)`);
3. the Levi group `P.leviGroup` is of inner type;
4. `P.leviGroup` has connected real points when `R` has.

## Proof

The proof is one line. `langlandsDecomposition_of_torusCentralizer`
(module `LanglandsDecompositionReduction`) proves
`LanglandsDecompositionReductionStatement`, the implication
`TorusCentralizerStatement → LanglandsDecompositionStatement`.
`TorusCentralizerStatement` is the conjunction of
`AdjointTorusCentralizerStatement` and `HullTorusCentralizerStatement`
(module `TorusCentralizerStatement`). They are proved by
`adjointTorusCentralizerStatement` (module `AdjointTorusCentralizerProof`) and
`hullTorusCentralizer` (module `HullTorusCentralizerProof`).

The first conjunct gives clauses 1–3 and the second gives clause 4. The
module `LanglandsDecompositionReduction` and its Markdown explain how.

## Sources

Both halves of `TorusCentralizerStatement` are forms of Borel, *Linear
Algebraic Groups*, second enlarged edition (1991), Corollary 11.12, printed
p. 152: the centralizer of a torus in a connected linear algebraic group is
connected. Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les
groupes de Lie réductifs. II* (1990), §1.2, printed p. 197, give the Langlands
decomposition of a parabolic subgroup in Harish-Chandra's class. They take the
Levi to be the largest Cartan-stable subgroup of the parabolic. Knapp,
*Representation Theory of Semisimple Groups* (1986), §V.5, (5.7) and
(i)–(iii), printed p. 133, gives the factors for the connected case.
