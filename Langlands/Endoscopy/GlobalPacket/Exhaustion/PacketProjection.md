# Component projection of a restricted tensor character

This is an internal character calculation for Arthur, *The Endoscopic
Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and
(1.5.3)–(1.5.5), and Mok, *Endoscopic Classification of Representations of
Quasi-Split Unitary Groups*, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and
(2.5.1)–(2.5.8).

`RestrictedOccurrences U` retains the occurrence indices of `Restricted` and
requires that they belong to the specified unramified sets `U v` outside a
finite set. This additional condition distinguishes being unramified from
having trivial local pairing. For a finite additive group `G`, a prescribed
character `ε` and a finite set of copies `C`, `projectedTrace` multiplies the
average of `ε (-s) * Z s` over `G` by the cardinality of `C`.

In `PacketProjectionStatement` a finite set `S` contains all exceptional
places of a tensor test. Outside it there is a unique unramified occurrence
at each place, with trivial pairing. The value `T` vanishes if any occurrence
outside `S` is ramified. Otherwise it is the product of local values `L` over
`S`. Each `loc v` maps the global group to the local component group.

For each `s`, the product `Z s` of local packet sums over `S`, weighted by
the local characters at `loc v s`, is the sum of the global values weighted
by the restricted pairing at `s`. The projected value equals the sum of `T`
over all copies of all occurrences with global pairing equal to `ε`.
Both sums are unordered. Labels may repeat. The hypotheses leave open the
realization of `T` by integrated traces, the determination of `C` and `ε`,
and the spectral identity relating this average to a discrete compression.
