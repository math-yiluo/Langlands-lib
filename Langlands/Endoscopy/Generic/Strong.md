# The strong generic member property

For a fixed Whittaker datum $\mathfrak w$ and the corresponding pairing,
`Langlands.Endoscopy.Generic.Strong` says that there exists a generic
member, that every generic member equals it and that its character is
identically one. In particular the uniqueness assertion includes generic
members with any label. The order of the arguments of `pairing` is member
first, component element second. The value can be a trace in any dimension.

In Conjecture D.1.1, $G$ is quasi-split connected reductive over a local
field of characteristic zero. The index type is the constructed tempered
packet for $\phi$ and the pairing is the trace of the assigned irreducible
representation of $\mathcal S_\phi$, with distinct members assigned distinct
isomorphism classes. These conditions specify **where** to assert the
property. They are separate from its definition. The predicate does not
construct packets, assign pairings, or check temperedness.

* `SmoothStrong U χ π pairing` uses smooth representation spaces at a
  nonarchimedean place. For the representative $(B,\chi)$ of $\mathfrak w$,
  supply the rational points $U$ of the unipotent radical and its
  nondegenerate character $\chi$. The actual space
  `Langlands.Whittaker.functionals U χ (π a)` consists of linear functionals
  $\ell$ satisfying $\ell(\pi_a(u)v)=\chi(u)\ell(v)$. Nontriviality of
  this vector space means a nonzero such functional exists.
* `ContinuousStrong` uses a continuous nonzero functional on the supplied
  topological smooth globalization at an archimedean place. The topology
  of that globalization matters. Each predicate is defined for arbitrary
  subgroup and character, so a specialization must provide the Whittaker
  datum and use the pairing for that same datum.
* `PacketStrong` applies `SmoothStrong` to the occurrences of a
  `Packet.PairedPacket` with one-dimensional component characters, with
  actions obtained via the label map. Distinct occurrences count separately.
  To apply D.1.1 one uses the connected packet in the source convention.
  In particular the full even orthogonal packet and its character group in
  §1.6 do not automatically give the connected packet and pairing. Restriction
  to the connected component group and passage to outer orbits require
  separate comparisons.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.2 p. 17 (datum), §§1.5–1.6 pp. 20–23 (packet conventions), D.1
p. 180 (Conjecture D.1.1), D.2 p. 182 (Remark D.2.2). The variants
express genericity using the functional spaces of the chosen realization.
