# Isolating a cuspidal contribution at a fixed norm

`KPFixedNormHeckeComparison.toComparison` gives a sufficient condition for
`KPHeckeSpectralComparison` when the positive terms can be tested by
nonnegative integer coefficients. This applies to products of local
characters by `exists_integral_product_test`. The argument only assumes
convergence separately at each value of a real label.

## One moment

Fix a positive-rank cuspidal class \(C\) over a number field and a finite set
\(V\) of finite places. For coefficients \(a\) indexed by \(I=\mathrm{Option}\,\iota\),
`KPHeckeMoment C V a` allows an auxiliary set \(J\) with coefficients \(b\).
For every \(w\notin V\) there is a complex algebra and a character of it
for each index of \(I\sqcup J\). Their values on each element are uniformly
bounded in the index, and one element realizes their complex conjugates
simultaneously. All indices of \(I\) have the same system as `none`.
For every finite \(T\) outside \(V\) and family of algebra elements \(h_w\),
the unconditional sum
\[
 \sum_{k\in I\sqcup J}(a\sqcup b)(k)\prod_{w\in T}\chi_{k,w}(h_w)
\]
exists and is zero. Each auxiliary index must satisfy one of two conditions.

* Its character differs from that of `none` at some place outside \(V\).
* It comes with isobaric data \(D\) distinct from `IsobaricData.ofCuspidal C`
  and spectral systems for \(C,D\). At almost all finite places outside
  \(V\) where both systems are defined, equality of the two characters
  implies equality of the Euler polynomials.

`KPHeckeMoment.hasSum` proves that \(a\) has sum zero. In the second case,
equality at every outside place would give equality of Euler polynomials
away from finitely many places. `HeckeIsolation.eq_ofCuspidal_of_sameEulerPolynomials`
applied with the isobaric rigidity part of `cuspidalSpectralRigidity` then
contradicts the distinctness of \(D\). The empty product gives summability,
so `boundedCharacterSeparation` isolates the fibre of `none`. Reindexing
this fibre by \(I\) proves the claim.

## Removing the label

`KPFixedNormHeckeComparison` uses the archimedean data of
`KPHeckeSpectralComparison` in the rank of \(C\), including the common Haar
measure, irreducible unitary actions and integrated operators \(A_i(g)\).
For a real label \(d\) on \(I\), every \(t\in\mathbb R\) and tests \(f,g\),
it requires the preceding moment for
\[
 a(i)=\mathbf1_{d(i)=t}\,c_f(i)\operatorname{tr}(A_i(g)).
\]
The auxiliary data may vary with \(t,f,g\). No relation between the label
and the archimedean actions is required.

Suppose for each \(i\in\iota\) some \(f\) makes all \(c_f(\mathrm{some}\ j)\)
natural numbers with a positive value at \(i\). If the label of `some i`
differs from that of `none`, take \(t\) equal to the former. The coefficient
at `none` vanishes. The one-moment result for every \(g\) and
`archimedeanUnitaryCharacterSeparation` give sum zero for the remaining
weights on the equivalence class of the action at `some i`. This is
impossible. A finite partial sum sufficiently far along and containing
`some i` would be a positive integer of norm less than one. Thus all labels
agree. Taking the label of `none` yields the uncut sum directly. The
conclusion allows empty auxiliary set and scalar algebras with identity
characters, so each Hecke product simply multiplies the sum by a scalar.

For products over finitely many totally disconnected locally compact
Hausdorff groups, take an irreducible admissible summand at the selected
index and admissible representations at all other indices. At each place
choose a compact open subgroup fixing a nonzero vector of the selected
representation. The test coming from the unit of its Hecke corner has
trace the dimension of fixed vectors in every representation. Multiplying
these dimensions proves `exists_integral_product_test`, including the
empty product. The corner and partial sum arguments adapt those of
`Langlands.Representation.Character.ProductTraceMultiplicityOne`.

## Origin and scope

The model for the label is the comparison in P. Mezo, *Comparisons of
general linear groups and their metaplectic coverings II*, equation (45)
and §13, printed pp. 572–575. The norm on the linear side is scaled by the
cover degree in that comparison. The predicate is an internal way to keep
the norm fixed during Hecke separation and then use archimedean separation
to dispense with it. The module supplies neither a global trace formula
nor the required local and isobaric identifications of its terms.
