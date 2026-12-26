# Comparing auxiliary embeddings by a central Weil cocycle

Arthur, *A stable trace formula I*, §4, p. 58, attaches a character
to the parameter on the kernel of an auxiliary extension. In the
comparison for Levi subgroups in §6, pp. 82–83, a fibre product gives a
common refinement. The embedding through one projection is compared
with the other by an adjusted embedding, differing from a standard
one by a central Weil cocycle. The associated character enters the
change of test function. We isolate the group and parameter calculation
in this construction. The statement below asks for the corresponding
refinement for two attached auxiliary data over a fixed realization.
It is a separate mathematical assertion, with explicit hypotheses on
the global Weil group and the correspondence as in `AuxiliaryCharacter`.

## Standard and adjusted embeddings

Write \(p:C\to A\) for the arrow between the designated groups of a
finer and a coarser extension and \(k:K_C\to K_A\) for its map on the
central kernels. Use a single pairing family for the attached data
\(P,Q\) on \(C,A\). In `Realization.QuasiSplitAuxiliary.Attached.Hom`
the standard map \(j:{}^LA\to{}^LC\) goes in the reverse direction.
`UpToCenter.Hom` supplies the geometric squares, continuity over the
Weil group, a comparison on dual maximal tori and pointwise centrality.
We additionally require injectivity, preservation of splitting sections
in the sense of `PreservesSplitting`, and agreement of the projection on
the finer kernel after \(j\) with pullback of the other projection by
\(k\). The splitting condition uses a pair of Galois splitting sections
and requires the indicated values over the Weil group to project to
the identity on both kernels.

The single continuous central cocycle \(c\) in `Hom.ratio` satisfies
\[
  \xi_C(x)=(c(w),1)\,j(\xi_A(x)),\qquad w=\operatorname{pr}(x).
\]
Here the equation on matrices is `compare` and the second coordinate
follows from the maps lying over the Weil group. `CentralTwist.adjust`
sends \(y\) to \((c(\operatorname{pr}y),1)y\). The cocycle identity
uses conjugation by the matrix of \(y\), which proves multiplicativity.
The second coordinate determines the multiplying factor, so cancellation
proves injectivity. Continuity follows in product coordinates.
Consequently `Hom.adjusted` is a continuous injective homomorphism
over the Weil group and `adjusted_embedding` gives exact equality on
the endoscopic extension.

For a second comparison \(A\to B\) with standard map \(j'\) and
cocycle \(c'\), `adjusted_comp` proves the corresponding equality
through both adjusted maps. `adjusted_comp_apply` gives the factor
\((c(w),1)j((c'(w),1))\) multiplying \(jj'(y)\) on the left.
This computation concerns composition of the L-maps. It does not
construct all the geometric and splitting witnesses for a composite
`Hom`.

## Kernels and fibre products

Let \(a_C,a_A\) denote the parameters of the attached data. Write
\(r(w)\) for the projection of \((c(w),1)\) to the dual of \(K_C\).
`Hom.parameter_eq` lifts \(w\) to the endoscopic extension using its
splitting and applies the projection cocycle identity to the adjusted
embedding. The first factor lies over \(1\), giving
\[
 a_C=r\,k^*a_A.
\]
Pullback preserves continuous torus cocycles by equivariance on
cocharacters. Cancellation in the displayed equation gives the cocycle
identity for \(r\), and continuity follows from the projection.
Both kernels are induced tori. This supplies the torus hypotheses for
multiplicativity and naturality of the normalized pairing. Thus
`Hom.character_eq` proves for \(z\in K_C(\mathbb A_F)\)
\[
 \lambda_C(z)=\langle r,z\rangle_{K_C}\,\lambda_A(k(z)).
\]
This is the direct parameter convention of `Attached`. For tests
transforming by the inverse character, the corresponding multiplier
on the kernel is the inverse of \(\langle r,z\rangle_{K_C}\).
The formula here concerns the kernel alone.

`FibreComparison P Q U` requires a categorical pullback of the two
designated projections over the common group and two comparisons
from \(C\), with the first cocycle equal to \(1\). Write \(k_1,k_2\)
for the induced kernel maps. `left_embedding` gives the first standard
lift exactly. Projecting and applying naturality gives `parameter_left`
and `character_left`. Substitution into the second comparison gives
`ratio_right`. Thus
\[
 a_C=k_1^*a_A,\qquad \lambda_C=\lambda_A\circ k_1,\qquad
 r_2=k_1^*a_A\,(k_2^*a_B)^{-1}.
\]
In product coordinates the last expression reads \((a_A,a_B^{-1})\).
The Lean formula uses the two pullbacks directly.

## Scope of `DominationStatement`

For a number field, a setting, a Weil model and a pairing normalized
for it, the definition asks for such a refinement of any two attached
data over the same realization. One choice must be unramified outside
every finite set of places outside which both inputs are unramified.
This uses `QuasiSplitAuxiliary.IsUnramifiedOutside` unchanged, including
the integral conditions and existence of lifts of inertia centralizing
the dual group. Centralization alone gives no assertion of trivial
cocycle values on inertia. The existence of this refinement is unproved
here.
