# Proof of the proper endoscopic terms on connected Hecke spaces

`heckeProper` proves [HeckeProperStatement](HeckeProper.md). This is the subtraction of the proper terms in Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–135, on the connected Hecke presentations of an ordinary diagram `A`. The Lean proof is a formal deduction from the fields of `HeckeDiagram.Inputs` and from the results on `Ordinary.Spectral.DiscreteInduction.Diagram` in the modules `DiscreteInduction` and `DiscreteComparison`. It does not follow a printed argument.

Fix a Hecke diagram `D` over `A` with `h : D.Inputs`, a site `i` and a radius $t\ge 0$. Each of the six fields of `D.ProperAt i t` comes from one private lemma in the namespace `HeckeDiagram`. The fields `quasi` and `children` both come from the same lemma, `reduction`.

## Matching pairs (`transfer`)

Let `c` be a proper class and let `f`, `g` be tests with `(D.M i c).Matches f g`. The field `realizes` gives an index `j` of the levels of the link `A.link i c` and source and target tensors `a`, `b`. Their adelic images are `(D.C i).extend f` and `(D.C (A.next i c)).extend g`, and `IsTransferAt` holds for `a` and `b` at the places of `j`. `Diagram.transferred_match`, with the nullity `null i t`, gives

$$\text{transferred}_{i,c}(t)(\text{extend}\,f) = \text{stable}_{\text{next}(i,c)}(t+\text{shift})(\text{extend}\,g).$$

The field `normalized` makes the shift zero, and `Diagram.stable` is by definition `Diagram.residual`. The right side is therefore `A.residual (A.next i c) t` on `(D.C (A.next i c)).extend g`. By definition this is `D.lower i t c g`.

## Inactive classes (`vanishes`)

Let $S\supseteq V$ be a level, `f` a test at level $S$ and `c` a class outside `D.active i S`. The field `inactive` of `admissible i` gives `(D.M i c).orbital (includeLevel f) = 0`. The stable evaluation of the zero test is zero, because `stable` is linear. So `includeLevel f` matches the zero test, and by the previous step the transferred value is `D.lower i t c 0 = 0`.

## The finite proper sum (`subtract`)

Let $S\supseteq V$, `f` a test at level $S$ and `g` a family of tests with `(D.proper i).Matching S f g`. Write $x$ for `(D.C i).extend (includeLevel f)`. By definition, `(D.C i).invariant t` is `(A.site i).ordinary t` composed with the extension, and `D.residual i t` is `A.residual i t` composed with the extension. `Diagram.residual_eq` gives `A.residual i t = (A.site i).ordinary t - A.proper i t`. So the difference of the two forms at `includeLevel f` is `A.proper i t x`.

`Diagram.proper_hasSum` says that the terms $\iota(c)\cdot$ `A.transferred i c t x` sum to `A.proper i t x`. By the previous step these terms vanish outside the finite set `D.active i S`. Then `hasSum_sum_of_ne_finset_zero` and uniqueness of sums show that `A.proper i t x` is the finite sum over `D.active i S`. For `c` in this set, `Matching` gives `(D.M i c).Matches (includeLevel f) (g c)`. The first step then replaces each transferred value by `D.lower i t c (g c)`. The coefficient `(D.proper i).iota c` is $\iota(c)$ by definition. This is `(D.proper i).Total ((D.C i).invariant t - D.residual i t) (D.lower i t)`.

## Stable reductions (`quasi` and `children`)

The lemma `reduction` proves, for every site `i` whose group is quasisplit, that `HeckeStage.StableReduction (D.X i) (D.residual i t)` holds. The radius $t$ is fixed throughout, since the shifts are zero. The proof is well-founded induction on `A.rank` (`WellFounded.induction` for `measure A.rank`). At a quasisplit site `i`, apply the constructor `StableReduction.subtract` to the following data.

- The system `D.proper i`, the trace `(D.C i).invariant t`, the residual `D.residual i t`, the level parts `D.R i t` and the forms `D.lower i t`.
- From the inputs: `trace i t` for the level expansion, `stable i` for stability of the residual, `spherical i` and `admissible i`.
- The finite proper sum of the previous section.
- For every proper class `c`, the reduction of `D.lower i t c`, which is `D.residual (A.next i c) t`. The site `A.next i c` is quasisplit by `Link.target_quasi` and has smaller rank by `Diagram.decrease`, so the induction hypothesis applies.

The field `quasi` is `reduction` at `i`. The field `children` is `reduction` at `A.next i c`, which is quasisplit by `Link.target_quasi`.

## Nonquasisplit sites (`other`)

Suppose the group at `i` is not quasisplit and `Comparison A i t` holds with a finite set `W`. `Diagram.endoscopic_eq_iff_above` turns the vanishing of `differenceAt` on the refinements containing `W` into `A.endoscopic i t = (A.site i).ordinary t`. `Diagram.endoscopic_other` identifies `A.endoscopic i t` with `A.proper i t` at a nonquasisplit site. With `Diagram.residual_eq` this gives `A.residual i t = 0`, and so `D.residual i t = 0` by `LinearMap.zero_comp`. Putting this into the finite proper sum turns `(D.C i).invariant t - D.residual i t` into `(D.C i).invariant t`. This gives the identity `(D.proper i).Total ((D.C i).invariant t) (D.lower i t)`.
