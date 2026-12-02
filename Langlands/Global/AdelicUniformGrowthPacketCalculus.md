# Differentiation of adelic integrals of uniformly growing families

`UniformGrowthPacketCalculusStatement` concerns a number field \(F\), an
affine group scheme \(G\) over \(F\), a matrix representation `rho` of positive
size, a smoothness witness `hsmooth`, and a differential commutator witness
`hcalc` for the archimedean enveloping action. Let \(b\) be an integrable complex
coefficient on a measured space \((Y,m_Y)\), and let \(f_y\) be a family in
`FinitePlotSmoothRationalFunctions F G`. On the set where \(b(y)\ne 0\) the
family is fixed by one open subgroup \(L\) of the finite adelic group and has
uniform moderate growth in the adelic representation norm. This means that
one real exponent works for all enveloping derivatives and all parameters in
that set, with a bound constant for each operator. For each adelic point \(g\)
assume that \(y\mapsto b(y)f_y(g)\) is almost everywhere strongly measurable.

The conclusion constructs a finite-plot-smooth rational-invariant adelic
function \(\Psi\), right fixed by \(L\). For every element \(u\) of the
archimedean complex enveloping algebra and every adelic \(g\), the integrand
is integrable and
\[
(u\Psi)(g)=\int_Y b(y)(u f_y)(g)\,dm_Y(y).
\]
Taking \(u=1\) gives the underlying integral formula.

## Proof

`uniformGrowthPacketCalculus` bounds the integrand for each \(u\) near each
\(g\) by a constant times \(\lVert b(y)\rVert\). Positivity and continuity of
the representation norm give a local upper bound for its fixed real power.
Outside the support of \(b\) the integrand vanishes. The proof obtains almost
everywhere strong measurability for successive real directional derivatives
from their difference quotients on the archimedean group. A finite linear
expansion in real differential words then supplies measurability for each
enveloping operator. Together these steps give the claimed integrability.

On each archimedean fibre, `contMDiff_integral_of_dominated_invariantDerivatives`
gives smoothness and differentiation under the integral for a single
direction, using the local majorants for every derivative. The integral with
\(u=1\) is left rational-invariant and right \(L\)-invariant by pointwise
invariance of its integrand. Near each adelic point the finite component stays
in its open right \(L\)-orbit, so the integral agrees locally with its smooth
archimedean fibre composed with the infinite projection. This yields
continuity on the full adelic group and permits the finite-plot-smooth
construction. Induction on real differential words proves the asserted
formula for their actions on \(\Psi\). Linearity and the spanning theorem
`exists_adelicDirectionalWordExpansion` extend it to all \(u\).

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics
426 (2023), 109107, Lemma 7.4, journal pp. 31–32, moves the central differential
operator inside the parameter integral defining an Eisenstein wave packet.
The statement here gives that differentiation step for the uniform adelic
growth family used to represent the continued Eisenstein series on compact
sets of unitary parameters. The implementation uses the invariant-derivative
domination theorem in `SmoothGroupParametricIntegral` on each archimedean
fibre.
