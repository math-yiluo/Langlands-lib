# Real strip bounds in the endoscopic recursion

Arthur, *A stable trace formula III*, Lemma 4.1, pp. 44–45, passes from
bounds for ordinary character evaluations to a common bound for the
ordinary, stable and endoscopic distributions. `Parameters.Supported`
expresses vanishing of the ordinary, residual and endoscopic slices beyond
one bound, uniform in the imaginary radius. The residual gives the stable
form at a quasisplit site.

`trace_witness` extracts a nonzero character evaluation of the prescribed
label from any nonzero ordinary slice. `supported_of_character` assumes
that for each projected test the sizes of the labels contributing nonzero
ordinary character evaluations are bounded, uniformly over all radii.
It also assumes that each link takes a bounded set of auxiliary labels to
a bounded set of source labels. Here size is a real function at each site.

The proof uses induction on rank. Apply the induction hypothesis to the
representative of the given test at a proper link. Beyond the image bound,
every member of the parameter fibre contributes zero. The fibre sum
therefore vanishes. Only finitely many transfers of the fixed test are
active. A common upper bound for those links and the ordinary bound works
for the entire subtraction and the endoscopic sum.

`Supported.residual` and `Supported.difference` give the homogeneous real
strip inequalities used for the selection limits when size dominates the
operator norm of the real part of each representative. The ordinary
character bound from the archimedean classification and the compatibility
of the actual parameter maps with the real norms are inputs.
