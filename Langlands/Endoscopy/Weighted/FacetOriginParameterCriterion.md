# A criterion for tame parameters

Write $K=F^{\mathrm{sep}}$ and $O$ for its valuation ring. This module
isolates the passage from regular functions to the conditions in
`TameParameters`. Let $D$ be a smooth $O$-algebra and let $q$ send
its integral sections to a Galois set $X$.

`HasTameRealization` means that a function $a\in D$ has an ambient
function $g:X\to K$ with $g(q(y))=y(a)$ for all sections. The function
$g$ must be equivariant for an open subgroup containing the fixing
subgroup of the framed tame field. For every $\sigma$ there must also
be $b\in D$ such that $g(\sigma q(y))=\sigma(y(b))$ for all sections.
This condition can be used even when $q$ has no equivariance property.

`of_regular_coordinates` assumes `HenselianParametersStatement` and
the tangent detection hypothesis at a given section $x$ for the family
of functions with tame realizations. It constructs tame parameters for
the image under $q$ of the residue fibre of $x$.

Apply the selection hypothesis to get a finite family $f_i$. Lift the
residues of $x(f_i)$ to unramified integers $t_i$ using
`fixedFieldResidueInclusion_bijective`. Subtracting the $t_i$ from the
ambient functions takes the tuple of residue classes bijectively to the
open unit polydisc. The composite with $q$ is bijective there, so the
ambient coordinates are bijective on the specified image. Intersect the
open subgroups of definition with the stabilizers of all the $t_i$.
The normal core is open by compactness and contains the fixing subgroup
of the tame field by normality of that subgroup.

The centers cancel in differences. For a given $\sigma$, write $b_i$
for the regular functions representing its translates after undoing
$\sigma$ on the outputs. `parameter_bound` and invariance of the
valuation under $\sigma$ give the nonexpansion estimate. For the
linear estimate take the coefficients of $b_i$ modulo $(\ker x)^2$
in the selected coordinates, apply $\sigma$ to the coefficients and
use them as the rows of the linear map. `parameter_error_lt` gives
the strict bound at every positive radius.
