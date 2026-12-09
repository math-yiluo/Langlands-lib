# Products of local box subgroups in the adelic cover

This module glues the local box subgroups `kpLocalBoxSubgroup` of the
module `KPExceptionalGlobalizationLocalBox` over the places of a number
field \(K\) containing a primitive \(n\)-th root of unity. The result is
a subgroup of the Kazhdan–Patterson adelic cover of
\(\mathrm{GL}_r(\mathbb A_K)\). As in that module, the local cocycles
are pulled back from \(\mathrm{SL}_{r+1}(K_v)\) to
\(\mathrm{GL}_r(K_v)\) along the determinant embedding and then
multiplied by the determinant twist \(H_v(\det g,\det h)^{c+1}\), where
\(H_v\) is the place pairing (`kpNumberFieldAdelicCocycleData`, built
from `steinbergAdelicKPCocycleData`). The box subgroups are built under the hypothesis
`hcoeff` that the Steinberg kernel maps \(\rho_v\) send each coroot
defect \(D_\alpha(a,b)\) to \(H_v(a,b)^{-1}\). The glued subgroup is a
subgroup of the whole adelic cover. For \(r\ge2\) it is not contained
in the preimage of the diagonal torus: at a finite place prime to \(n\)
outside \(S\cup T\) its factor is the full lifted level, which contains
the lift of an integral transvection. The module proves that its intersection with the preimage
of the diagonal torus is an open subgroup of that preimage. It also
proves that the glued subgroup, multiplied by the glued subgroup of
\(n\)-th powers, meets the coefficients \(\mu_n\) only in \(1\).

## Gluing

`isOpen_kpAdelicLocalProduct_of_isOpen`: let each local cover carry a
topology making it a topological group, and let the lifted level
`liftedLevel` be open at almost all places. Let \(W_v\) be local
subgroups of the local covers whose traces on the preimage
`kpLocalTorusPreimage` of the local diagonal torus are open in that
preimage, such that at almost all places \(W_v\) contains the part of the
lifted level lying over the diagonal torus. Then the trace of the
restricted product `kpAdelicLocalProduct` of the \(W_v\) on the preimage
`kpAdelicTorusPreimage` of the adelic diagonal torus is open in that
preimage, for the adelic topology `adelicTopology`. In Lean both traces
are expressed with `subgroupOf`.

Proof. Write the trace of \(W_v\) as the trace of an open set \(O_v\) on
the local torus preimage. Take \(U_v\) to be the lifted level at the almost all
places where it is open and contained in \(W_v\) over the torus, and
\(U_v=O_v\) elsewhere. The coordinate box \(\prod_v U_v\) is open in the
restricted product of the local covers. The cover map to the adelic
cover is an open quotient map (`coverMap_isOpenQuotientMap`), so the
image of the box is an open neighbourhood of \(1\). An element of this
image that lies over a diagonal matrix has, at each place, a component
that lies over a diagonal matrix and in \(U_v\), hence in \(W_v\). An
open subgroup criterion (`Subgroup.isOpen_of_mem_nhds`) concludes.

## Local boxes

- `units_mem_nhds_one_of_normed`: in a normed field, the units of a
  subring containing the closed unit ball form a neighbourhood of \(1\).
- `units_kpNumberFieldIntegralRings_mem_nhds`: at every place \(v\), the
  units \(\mathcal O_v^\times\) of the integral ring
  `kpNumberFieldIntegralRings` form a neighbourhood of \(1\) in
  \(K_v^\times\). At an infinite place the integral ring is all of
  \(K_v\).
- `kpUnitTupleSubgroup v`: the tuples in \((\mathcal O_v^\times)^r\).
- `kpUnitPowerBox n v`: the tuples \(\beta^n\) with
  \(\beta\in(\mathcal O_v^\times)^r\).
- `kpTupleProd v`: the product of the entries of a tuple, as a
  homomorphism \((K_v^\times)^r\to K_v^\times\).
- `kpAuxiliaryBox e v`: the tuples of integral units whose product is the
  \(e\)-th power of an integral unit.
- `unitTuple_mem_nhds`, `eventually_pow_mem_kpUnitPowerBox`,
  `eventually_pow_mem_kpAuxiliaryBox`: for \(\theta\) near \(1\) in
  \((K_v^\times)^r\), the tuple \(\theta^{2n}\) lies in
  `kpUnitPowerBox n v` and in `kpAuxiliaryBox (2 * n ^ 2) v`. For the
  second: near \(1\), \(\theta\) has integral unit entries and
  \(\prod_k\theta_k=u^n\) with \(u\) an integral unit, because the
  \(n\)-th power map sends neighbourhoods of \(1\) to neighbourhoods of
  \(1\) (`image_pow_mem_nhds_one_placeCompletion`). Then
  \(\prod_k\theta_k^{2n}=u^{2n^2}\).
- `units_of_diagonalUnits_mem_integralSubgroup`: a diagonal matrix in
  \(\mathrm{GL}_r(\mathcal O_v)\) has integral unit entries.
- `isKPPlacePairingTrivial_kpUnitPowerBox`,
  `isKPPlacePairingTrivial_kpAuxiliaryBox`: the torus pairing vanishes on
  `kpUnitPowerBox n v` at every place, since it vanishes on \(n\)-th
  powers (`isKPPlacePairingTrivial_range_pow`). It vanishes on
  `kpAuxiliaryBox e v` at the places prime to \(n\), where the place
  pairing is trivial on integral units
  (`torusPairing_kpNumberFieldPlacePairing_units`).

## The box products

`kpExceptionalBoxFamily S T v`, for finite sets \(S\) and \(T\) of
places, is:

- the box subgroup over `kpUnitPowerBox n v` if \(v\in S\);
- the box subgroup over `kpAuxiliaryBox (2 * n ^ 2) v` if \(v\notin S\),
  \(v\in T\) and \(v\) is prime to \(n\);
- the lifted level otherwise.

`kpExceptionalBoxProduct S T` is the restricted product of these local
subgroups. `kpPowerBoxProduct` is the restricted product of the box
subgroups over the \(n\)-th powers \(\{\beta^n\}\) of all tuples.

`isOpen_kpExceptionalBoxProduct`: let each local cover carry a topology
making it a topological group whose projection to
\(\mathrm{GL}_r(K_v)\) is a local homeomorphism. Let the lifted level be
open at almost all places, and open at every place outside \(S\). Then
the intersection of `kpExceptionalBoxProduct S T` with the preimage of
the adelic diagonal torus is open in that preimage. This is the gluing
statement above. The traces of the local factors on the local torus
preimages are open by `isOpen_kpLocalBoxSubgroup` and the neighbourhood
statements of the previous section. Outside \(S\cup T\) the local factor
is the full lifted level, whose trace on the torus preimage is open
because the lifted level is open.

`eq_one_of_inl_eq_mul`: suppose every place outside \(S\) is prime to
\(n\). Let \(w\) be in `kpExceptionalBoxProduct S T`, \(x\) in
`kpPowerBoxProduct`, and \(a\in\mu_n\) with
\(\iota(a)=w\,x\). Then \(a=1\).

Proof. Write \(w\) and \(x\) as images of restricted families \(f\) and
\(g\) with \(f_v\) in the local factor at \(v\) and \(g_v\) in the box
subgroup of \(n\)-th powers. Since \(\iota(a)\) lies over the identity,
\(f_v g_v\) lies over the identity at every place. First, \(g_v\) lies
in the local factor of the box product at every place:

- at \(v\in S\), and at tame \(v\in T\setminus S\), \(g_v\) lies over the
  inverse of the diagonal matrix of \(f_v\), whose entries form a tuple
  in the box. The box subgroup over the \(n\)-th powers and the local
  factor contain the same elements over this matrix
  (`mem_kpLocalBoxSubgroup_of_mem`);
- at the remaining places, which are prime to \(n\), \(g_v\) lies over
  the diagonal matrix of \(\beta^n\) and over the inverse of the matrix
  of \(f_v\). That matrix is in \(\mathrm{GL}_r(\mathcal O_v)\), so each
  \(\beta_k^n\) is an integral unit. Then each \(\beta_k\) is an integral
  unit (`mem_units_kpNumberFieldIntegralRings_of_pow_mem`), and \(g_v\)
  lies in the lifted level by `mem_liftedLevel_of_left_eq_one`.

So \(f_v g_v\) lies in the local factor over the identity. A box subgroup
meets the fibre over the identity only in \(1\)
(`eq_one_of_mem_kpLocalBoxSubgroup`), and so does the lifted level, the
image of a section. Hence \(fg=1\), so \(\iota(a)=1\) and \(a=1\).

## Origin

The box products are an auxiliary construction, derived here and not
taken from the literature. They serve to globalize exceptional central
characters of the Kazhdan–Patterson cover (D. A. Kazhdan and
S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984)). That
paper starts its globalization from a global exceptional quasicharacter
(Theorem II.2.1, p. 118) and deduces local results from it
(Corollary II.2.6, p. 127). The intersection of the box product with the
covered adelic diagonal torus is an open subgroup of that torus, and the
box product meets \(\mu_n\) trivially, even after multiplication by the
box product of \(n\)-th powers. The level of the box product at the
auxiliary places \(T\), \(2n^2\)-th powers of integral units, serves to
control global units in the module `KPExceptionalGlobalizationStar`.

The local covers follow the paper's §0.1: its torus formula
(p. 39) uses one factor \(H_v(t_i,u_j)\) for each \(i<j\), and the
parameter \(c\) enters through the factor \(H_v(\det t,\det u)^c\)
(p. 41). The full lifted level at almost all places is that of the
adelic cover of §0.2 (pp. 49–50).
