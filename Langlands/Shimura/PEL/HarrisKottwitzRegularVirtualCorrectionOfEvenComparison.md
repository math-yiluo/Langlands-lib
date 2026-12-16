# Regular virtual correction from the even-degree comparison

`HarrisKottwitzRegularVirtualCorrectionOfEvenComparisonStatement` is the implication

```lean
HarrisKottwitzRegularVirtualEvenComparisonStatement D C P v hAway U compatibility B t →
  HarrisKottwitzRegularVirtualCorrectionStatement D C P v hAway U compatibility B t
```

Fix the Harris data, the place `v` above `p`, the Frobenius extension `U` of
period `r` and the triple `t`. In the division case with `t` virtually
admissible, the comparison applies to each supplied reference `Z` of rational
type `t.rational` when $[E:\mathbb Q]n$ is even. It gives a rational away
frame for a change $b_0$ and a matching change $b_p$ at $p$ for a Dieudonné
realization $\Delta$. Writing $N_F(b)$ for `b.EvenAt L F 1`, it also gives

$$
N_{\mathbb Q_p}(b_p) \iff
  \bigl(N_{\mathbb Q_p}(b_0) \iff N_{\mathbb R}(b_0)\bigr).
$$

The conclusion is `CanCorrectVirtual compatibility U t Z` for **every** such
`Z` in either parity. It requires an unobstructed matching family, a global
lift for every unobstructed family, and a polarized realization for every
matching family and lift. A single $\Delta$ serves both matching and
realization for the given `Z`. The implication assumes no existence of a
reference.

This is a derived criterion. `VirtualReference.RationalAwayFrame.exists_differences`
converts the comparison into the finite parity condition used by
`harrisKottwitzRegularVirtualParityReduction`. The motivation is the passage
from local differences to a global change of polarization in R. Kottwitz,
*Points on some Shimura varieties over finite fields* (1992), proof of
Lemma 18.1, pp. 439–440 (`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`).
Kottwitz uses the product of local characters there. The displayed norm tests
belong to the regular Harris formulation in the Library.
