# Prescribing the spectral coordinate of a root ray

`RootSpectrum.graded` constructs the evaluation axes from graded Weil data
and a nonzero real value \(u_\alpha\) for each positive normalized ray.
The arguments are functions on the whole split dual, whose values are used
on the positive rays and extended to negative rays by `ofPositive`. In
particular, reversing orientation negates the axis and dualizes the blocks.

For the trace dual \(H_\alpha\) of a nonzero linear form \(\alpha\),
positivity of the trace form on the split part gives
\(\alpha(H_\alpha)>0\). `traceVector` is the rescaling
\[
 X_\alpha = \frac{u_\alpha}{\alpha(H_\alpha)} H_\alpha.
\]
It has the prescribed evaluation and is trace dual to a nonzero multiple
of \(\alpha\). These facts prove `graded_eval` and `graded_traceAxes`
for the root directions of `ArchimedeanRootDirections`. The value refers
to the normalized linear form \(\alpha\). An actual root \(\beta\) on that
ray is \(|\beta(S.\mathrm{regularElement})|\alpha\), which matters when
choosing \(u_\alpha\) from a root chart.

`graded_axisAt` characterizes the transported vector in any compact label.
A proposed vector must represent some multiple of the transported form
under the trace pairing and have the required evaluation. Pairing it
against the constructed vector in both orders shows the two multiples
agree, since the common evaluation is nonzero. Uniqueness of the trace
dual then gives equality. The construction leaves the choice of grades
and numerical evaluations to the particular spectral data.
