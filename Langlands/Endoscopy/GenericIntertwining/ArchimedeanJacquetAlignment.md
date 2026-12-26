# Jacquet families under a change of Weyl representative

This is a composition step for the archimedean comparison in AGIKMS, Theorem 1.8.1 and §§2.1–2.3. It accounts for the choice of representative when composing two normalized Weyl operators.

Let $a:P\to Q$, $b:Q\to S$ and $w:P\to S$ be lifts with product data $p$. Write $z=p.z$ for the source zero Levi element in the relation $\dot w=\dot b\dot a z$. Let $σ$ be the inducing representation and $ω$ the inducing linear form.

## Transport to the product target

`Product.unalign` maps the target induced with $wσ$ to the target induced with $b(aσ)$ at an arbitrary common split parameter. On sections it acts pointwise by $σ(z)$. Composing derivatives with this continuous linear map preserves smoothness. The Levi transport identity for $z$ gives the induction law. `parameter_eq` identifies the split parameters of the two targets, and `unalign_align_val` shows that applying `unalign` after `align` returns the same underlying function.

Assume $ω(σ(z)v)=kω(v)$ for all $v$ with $k\ne0$. For a family $Ω$ on the iterated target, `alignedFamily` is the pullback by `unalign`, divided by $k$. `alignedFamily_entire` proves that it has the same Jacquet integral normalization for $ω$. In the chamber the integrand on the chosen target is $k^{-1}$ times the iterated integrand evaluated on the transported section. Analyticity follows because `unalign` carries flat families to flat families. `alignedFamily_nonzero` preserves everywhere nonvanishing by writing any target parameter as $wν$ via the inverse split map, then evaluating on `align` of a section at $b(aν)$.

## Composition

For a unitary $σ$ and admissible transported representations, suppose the two families have `JacquetComparison` at $ν$ and $aν$ with scalars $r$ and $s$, the same inducing form and the same intermediate cell and Whittaker character. `EntireJacquet.unique` identifies the two intermediate families. Evaluating `alignedFamily` on `align` introduces $k^{-1}$, so `aligned_step` changes the second scalar to $sk$. The regular comparison for `joinFamily` obtained by `jacquetComparison_join` has scalar $r(sk)$ and the original outer cells.

`jacquetComparison_of_integrals` transfers this result to a specified family for $w$ at imaginary $ν$ for irreducible unitary $σ$. It uses the three `ByIntegral` presentations, quotient measure laws, a measure-preserving product chart, `NoCancellation`, and factorization of the multipliers on a nonempty open set. The quotient measures must be finite on compacts with the first two s-finite. Unitarity and irreducibility give admissibility after transport. `normalizedBy_join` identifies the joined and specified normalizations through the same unnormalized family. Regularity on the imaginary axis permits specialization to the specified operator.
