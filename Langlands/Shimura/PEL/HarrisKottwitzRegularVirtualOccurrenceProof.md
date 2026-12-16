# Regular virtual occurrence

`harrisKottwitzRegularVirtualOccurrence` proves
`HarrisKottwitzRegularVirtualOccurrenceStatement`, the sufficiency direction
for regular virtual occurrence in the division case of R. Kottwitz, *Points
on some Shimura varieties over finite fields* (1992), Lemma 18.1,
pp. 437–440.

Apply `harrisKottwitzRegularVirtualOccurrenceReduction` to the reference
existence theorem at the rational component of the triple and to
`harrisKottwitzRegularVirtualCorrection` at the whole triple. The reduction
uses the given $\delta$ as the auxiliary lattice and norm witness for
reference existence. For the resulting reference $Z$, correction supplies
$\Delta$ and an unobstructed matching family. Localize this family from a
global change $b$ and realize that lift. The resulting polarized virtual
datum has the prescribed away and crystalline classes with this same
$\Delta$ and period. The witness retains $Z$, $b$ and the rational
intertwiner in `ChangedBy`.
