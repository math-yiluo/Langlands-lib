# Regular virtual correction for an arbitrary reference

`harrisKottwitzRegularVirtualCorrection` proves
`HarrisKottwitzRegularVirtualCorrectionStatement`. Under division and virtual
admissibility it gives `CanCorrectVirtual` for **every** supplied reference
$Z$ of the prescribed rational type. This is the correction in R. Kottwitz,
*Points on some Shimura varieties over finite fields* (1992), Lemma 18.1,
pp. 439–440. The comparison of the product obstruction corresponds to Lemma
15.2, pp. 425–429, and the change of polarization to Lemmas 17.1–17.2,
pp. 434–435.

Apply `harrisKottwitzRegularVirtualCorrectionOfEvenComparison` with
`harrisKottwitzRegularVirtualEvenComparison`. Here is how the three clauses
of the conclusion follow.

* The parity reduction uses the fixed field degree $[E:\mathbb Q]n$. In odd
  degree the separate away and crystalline comparisons suffice. In even
  degree the comparison gives a pair of changes $b_0,b_p$ with an away frame
  and a match at $p$ for one Dieudonné realization $\Delta$. The local norm
  tests of $b_p$ at $p$ and of $b_0$ at $p$ and infinity have an even number
  of failures. `VirtualReference.RationalAwayFrame.exists_differences` then
  gives a matching family of finite parity. In either case the degree
  criterion gives an unobstructed matching family.
* `VirtualDifferences.exists_localizes_of_unobstructed` gives a global lift
  for every unobstructed family, without a matching hypothesis.
* For any matching family and any lift, `harrisKottwitzVirtualChangeRealization`
  uses the neutral real class to rescale the change by a rational factor and
  repolarize $Z$. The identity rational intertwiner and the inverse factor
  witness `ChangedBy`. Transport of the away and crystalline frames gives
  `Realizes` with the original period and the very same $\Delta$ used for the
  differences.
