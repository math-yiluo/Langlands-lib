# Proof of compact type detection for twisted traces

`CompactTransfer.traceOccurrence` proves `TraceOccurrenceStatement`.
The argument concerns the support bound of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1),
p. 461, with the twists of IV.1.2, pp. 427–428. Compare the use of
compact types in Delorme–Mezo, *A twisted invariant Paley–Wiener theorem
for real reductive groups*, §7, pp. 365–367.

The norm of the group height attains a maximum on the compact subgroup.
Squaring a maximizer doubles this norm by additivity, so the maximum is
zero. It follows in `twist_compactAction` that a complex height twist
leaves the ordinary compact action unchanged.

Fix a vector \(x\) and a point \(\delta\) of the twisted space. On the
span of the left compact translates of \(f\) consider the map
\[
  \varphi \longmapsto \int_G \varphi(g\delta)\,\pi(g)x\,dg .
\]
Integrability for \(f\) gives integrability for its translate by \(k\)
by the substitution \(g\mapsto k^{-1}g\) and application of the bounded
operator \(\pi(k)\). Induction on the span extends this to all \(\varphi\).
Linearity of the Bochner integral now gives a linear map. Left invariance
of the measure and the representation law make it an intertwiner.

In `trace_detects` the integrated operator has nonzero trace, hence it
acts nontrivially on some vector \(v\). Take \(x=\widetilde\pi(\delta)v\)
above. The image of \(f\) is precisely this nonzero operator value.
By `mem_typeSum_iff` from `CompactOrbitsProof`, the allowed left types
generate the cyclic representation of \(f\). The intertwiner therefore
sends \(f\) into the sum of the same types in the Hilbert space. Since
the image is nonzero, at least one intertwiner from an allowed type is
nonzero, hence injective by irreducibility.

Finally, suppose no allowed type occurs in the compact model of a
label. Every generating trace for that label must vanish on \(f\),
since removing the height twist and composing the resulting injection
with the model embedding would exhibit such an occurrence. Induction
on the span gives vanishing of the coordinate functional. Under the
finite occurrence hypothesis, the union of the occurrence sets over
the finite type bound thus bounds the support uniformly in \(f\).
