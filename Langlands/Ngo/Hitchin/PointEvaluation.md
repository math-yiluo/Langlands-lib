# Evaluation in the coefficient fibre at a mark

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §5.3.1 and Lemma 5.3.2, pp. 93–94, evaluates a characteristic
section at a fixed geometric point. Work over a base `B` over which the mark
is a section `x` of `X → B`. The construction then also works in families.

For `S` over `B`, `constantMark` is the map from `S` through `x` to `X`.
A parameter `a` is a map from `S ×_B X` to the coefficient scheme `C` over
`X`. Restricting it to the graph of the mark gives a map to `C` over `x`.
Together with the structure map of `S`, it gives `pointEvaluation X x hx a`
into the fibre `C ×_X B`, where `hx` is the section identity for `x`. The two
projection formulas follow directly from the pullback construction.

## Splitting hypothesis

In the proof of Lemma 4.7.2, pp. 64–65, Ngô uses a finite étale cover over
which the coefficients become a direct sum of powers of the twisting line
bundle. `EtaleSplit E r` requires one finite étale surjection over which all
the modules `E i` become free of ranks `r i`. `HasSplitPresentation D C`
requires a finite family of such modules, locally free of those ranks on the
base, with positive weights `w i` and a `LinearStructure` on `C` with pieces
`E i ⊗ D^(w i)`. Thus the cover trivializes the untwisted factors. The line
bundle `D` itself need not become trivial on this cover.
