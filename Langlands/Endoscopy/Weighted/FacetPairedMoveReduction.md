# Partner moves from fixed points on translated fibres

## The set of possible lifts

`OriginFibre.translatedFibre M h a z` is the left translate by a geometric
point $a$ of the shifted reduction fibre `OriginFibre.fibre M h z`. Write
$H$ for the chart image of $h$. The points of this set are the $y$ for
which $H a^{-1} y H^{-1}$ is the generic point of an integral section of
$M$ reducing to $z$. This definition comes from rewriting the two shifts in
a change of apartment. If the recharting element is $g$, the target torus
shift has image $J$ and $a=gJ^{-1}H$, then
$$
 H a^{-1} y H^{-1}=Jg^{-1}yH^{-1}.
$$
`OriginMove.translated_mem` applies the identity to a known section.
`OriginMove.translated_lift` uses it in the opposite direction after
`OriginFibre.exists_geometric` descends a Galois-fixed $y$ to a rational
point. In particular, the order of the factors in the left translation is
essential.

## Paired sections

`OriginMove.pairedSections` is conditional on a fixed-point property in the
second field. With the chosen origin and source shift, a Galois-stable
translated fibre whose translator is fixed over the tame field must contain
a Galois-fixed point. The conclusion keeps the given move $n$ on the first
side and produces a partner $n'$ and two sections with the same reduction.
The two source power shifts and the common normalized rational split chart
are supplied as inputs.

1. Realize the transport and source position in the split chart by
   `splitRealization`. Choose origin models using `pairedCoboundary`, so
   matched shifts will give matching shifted coboundaries.
2. The first transporter is fixed over the tame field, even after its
   inclusion in the ambient group. `OriginMove.exists_section` supplies a
   centrally corrected tame target $w_0$, a power shift $J$ for $w_0$ and
   the section with generic point $Jg^{-1}nH^{-1}$. Denote its reduction by
   $z$. Choose the shift $J'$ at that same $w_0$ in the other field.
3. The point $a^{-1}n$ belongs to the first shifted fibre at $z$, and
   $a(a^{-1}n)$ is Galois-fixed. Apply `OriginFibre.translated_stable`
   with the matching coboundaries to get stability of the second translate
   at $z$. The translator $a'=g'(J')^{-1}H'$ is fixed over the tame field.
4. The fixed-point hypothesis and `translated_lift` give $n'$ and a section
   at $z$. The correction preserves root values and rational character
   values on the first side. `OriginMove.central_transfer` gives the latter
   equality on the second side. Thus `OriginMove.carriesTo` proves that
   $n'$ moves to the prescribed target $w$.

## Leading terms

`pairedMove_of_translated_fixed` reduces `FacetPairedMoveStatement` to the
fixed-point property for stable translates under the indicated good prime,
rank, transport, position and shift hypotheses. The split chart is obtained
by `splitModelGood_of_pieces` and the shifts by `Chart.exists_powerShift`.
Apply `pairedSections` once, before choosing any depth or Lie vectors.
The equality of reductions gives the inverse leading-term assertion by
`OriginMove.inverse_leading` at every depth with denominator prime to the
residue characteristic. The fixed-point property itself is an input to this
reduction.
