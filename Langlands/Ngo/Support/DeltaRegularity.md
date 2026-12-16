# The affine dimension strata and δ-regularity

Let \(P\) be a smooth commutative group scheme of relative dimension
\(d\) over \(S\). Write \(\delta_s\) for the dimension of the connected
affine kernel in the geometric Chevalley decomposition of the identity
component above \(s\). This is `AbelianScheme.HasAffineDimensionAt`.

`affineDimensionStratum P δ` is the set \(S_\delta\) of points with
\(\delta_s=\delta\). `IsDeltaRegular P` means
\[
  \delta\leq \operatorname{codim}_S(S_\delta)
  \qquad\text{for every }\delta\in\mathbb N.
\]
Here `schemeCodim` takes the infimum of point coheights, with value
\(\infty\) on the empty set. This definition uses the underlying sets of
the strata and requires no choice of scheme structures. On a subset \(Z\),
`HasMinimumAffineDimension P Z δ` requires that the value \(\delta\)
occur on \(Z\) and bound all its values from below.

`DeltaRegularityStatement` gives the following assertions.

* Every nonempty \(Z\) has a unique minimum \(\delta_Z\).
* δ-regularity is equivalent to bounding \(\delta_s\) by the coheight
  of \(s\) at every point. It implies \(\delta_Z\leq\operatorname{codim}_S Z\)
  for every \(Z\) with a minimum, persists under flat base change, and
  forces \(\delta_s=0\) at every generic point of an irreducible component.
* Suppose affine dimension is nondecreasing under specialization
  (`AffineDimensionSpecializes P`). Then the value at a generic point
  of \(Z\) is exactly its minimum. In this case testing the minimum
  inequality on irreducible closed \(Z\) suffices for δ-regularity.

These are the codimension arguments in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§7.1.5–6, pp. 112–113. The direction used in the
deduction of Theorem 7.2.1 from Proposition 7.2.2 (p. 114) applies to
arbitrary subsets by the infimum formula. Only the last assertion uses
the specialization property. Its geometric justification and the
constructibility of the strata are separate questions.
