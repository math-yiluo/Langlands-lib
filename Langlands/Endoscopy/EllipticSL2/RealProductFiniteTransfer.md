# Fixed genuine and auxiliary transfers for finite products

For selected real places of a number field \(K\), write \(d_i\) for
the image of \(d\in K\) at place \(i\), assumed nonsquare. Use Borel Haar
measures \(\mu_i\) on \(\mathrm{SL}_2(\mathbb R)\), torus measures \(dt_i\),
and real units \(a_i,t_i\). Given a tuple of group tests \(f\), first
apply `testTransfer` with constants `realLambda` at \(a_i\) and parameters
\(t_i\). Transport this tuple of torus tests to the root covers to obtain
`genuineTransfer`. For smooth auxiliary characters \(\rho_i\),
`classicalTransfer` takes the image under `compare`. Both maps are fixed
before choosing any samples or lifts.

## Regular rows

Take a finite selection of places as above and a finite set \(S\) of
finite places with coordinate condition \(W\). Let \(u_i\) lie outside
the local norm group. Require `CompatibleOrbits` for \(\mu_i,dt_i\)
and the chosen regular measures \(\nu_i\) at every regular point.
For every sample \(v\) choose a tuple \(\sigma(v)\) in the fibre products
of auxiliary groups and root covers projecting to \(v\).

`genuineTransfer_read` proves the regular identity using `root_eq`,
`read_transport` and `testTransfer_regular`. `genuineTransfer_rows`
combines it with any Schwartz–Bruhat test in the finite coordinates,
multiplied on both sides by any sample factor \(Q\) in \(\mathbb C^\times\).
For the auxiliary identity take real units \(s_i\), characters \(\chi_i\)
satisfying `IsChi`, and torus characters \(\theta_i\) with
\[
  \operatorname{rootParameter}(\chi_i)(x)\,
  \theta_i(x/\bar x)=1
\]
for every local extension unit. `classicalTransfer_rows` applies
`auxiliary_eq` and `read_compare` to the genuine identity. Each side
acquires the same comparison character.

## Singular values

Assume in addition that \(d\) is nonsquare over \(K\), that there is
at least one selected real place and that \(W\) is open. On the source
use a finite family of central tuples, Jordan quotient measures for
each tuple, place and orbit sign, and finitely supported complex
coefficients \(p\) on `LocalRow d W` for each tuple and sign pattern.
On the target use a finite sum of readings at lifts \(b_k\) with
finitely supported coefficients \(c_k\) on the same space. These
criteria do not require distinct source tuples or any particular
projection for \(b_k\).

`finiteGenuine_graph_iff` and `finiteAuxiliary_graph_iff` equate
interpolation with singular equality for every \(f\) and its fixed
transfer, keeping the same finite test. `finiteGenuine_matches_iff`
and `finiteAuxiliary_matches_iff` equate interpolation with singular
equality for **every** pair having equal regular rows, including pairs
with different finite tests. In each case the proof uses the regular
identity and `interpolate_read_finite` in the criteria of
`RealProductTransferCriterion`. For the auxiliary sample lifts,
`project_units` obtains the needed projection from the defining equation
of the fibre product. The conclusions concern pure tensors and the
indicated finite sums of readings.
