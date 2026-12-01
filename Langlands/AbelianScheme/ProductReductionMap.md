# Products of reduced morphisms on the reduction of a product of abelian schemes

Let \(R\) be a commutative ring and \(I\subset R\) an ideal. For a scheme \(X\)
over \(R\), `quotientReduction f I` is \(X_0=X\times_R R/I\). For abelian schemes
\(A,B\) over \(R\), the product \(A\times_R B\) is `A.X ⊗ B.X`.

- `fstReduction A B I`, `sndReduction A B I`: the reductions of the two
  projections, maps \((A\times_R B)_0\to A_0\) and \((A\times_R B)_0\to B_0\)
  (`reductionMap`). `snd_comp_eq` is the equation used for the second one.
- `hom_quotient_over`: a homomorphism \(c\colon A'_0\to A_0\) of the reductions
  (`quotientBaseChange`) lies over \(R/I\).
- `reducedHom c`: the same morphism, typed between the reductions of the
  underlying schemes, with `reducedHom_snd`.
- `productReductionMap a b`: for \(a\colon A'_0\to A_0\) and
  \(b\colon B'_0\to B_0\), the morphism
  \((A'\times_R B')_0\to(A\times_R B)_0\) reducing \(a\times b\). Its composite
  with the reduction map of \(A\times_R B\) is the point
  `productReductionPoint a b`, with components \(a\) and \(b\) applied to the
  reduced projections. Its composites with the reduced projections are the
  reduced projections followed by \(a\), respectively \(b\)
  (`productReductionMap_fstReduction`, `productReductionMap_sndReduction`), and
  it lies over \(R/I\) (`productReductionMap_snd`).
- `swappedProductReductionMap a b`: for \(a\colon B'_0\to A_0\) and
  \(b\colon A'_0\to B_0\), the morphism \((x,y)\mapsto(a(y),b(x))\), with the
  analogous lemmas.
- `quotientReductionMap_product`: the reduction map of \(A\times_R B\) is the
  point whose components are the reduced projections followed by the reduction
  maps of \(A\) and \(B\).

All proofs compare morphisms into fibre products by their two projections
(`pullback.hom_ext`), using `reductionMap_fst` and `reductionMap_snd`.
