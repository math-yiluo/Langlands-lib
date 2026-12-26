# Arthur's splitting formula at zero with an exponential factor

The module `Langlands.Endoscopy.Weighted.SplittingAtZeroProof` proves
`Langlands.Endoscopy.Weighted.SplittingAtZeroStatement` of
`Langlands.Endoscopy.Weighted.HeightSplitting` (`splittingAtZero`). This is the Euclidean form of
Waldspurger's formula 4.7(4) (Waldspurger, *Endoscopie et changement de caractéristique :
intégrales orbitales pondérées*, Ann. Inst. Fourier 59, 2009). It is the value at `0` of Arthur's
splitting formula (Arthur 2005, Lemma 17.4), applied to a `(G, M)`-family `{c_P}` and the
exponential family `d_P(iΛ) = exp(−iΛ(H_P))` of an orthogonal set `{H_P}`.

## The proof

- `isFamily_familyMul`: the product `c·d` is a family. `GMFamily.smoothExtension` gives a smooth
  `f` equal to `c_M` of the product on `weightRegular`. Since `weightRegular` is dense
  (`dense_weightRegular`), the value `familyZeroValue` of the product is `f(0)`.
- `exists_smooth_cQM` gives smooth `cQ Q` equal to `c_M^Q` on the regular set of the Levi
  component. `cM (leviRoots R Q) a (fun S => c (Q ∪ S))` is `cQM R a c Q` by definition, so
  `familyZeroValue` of the Levi family is `cQ Q 0`.
- `tendsto_dPrime` (Arthur 1981, Lemma 6.1) gives smooth `g Q` equal to `d'_Q` on
  `primeRegular R a Q`, which is dense (`isOpen_dense_primeRegular`).
  `dPrime_heightFamily_faceHeight` shows that for an orthogonal set, `d'_Q` of the exponential
  family of `H` is `d'_Q` of the constant heights `faceHeight R a H Q`. Hence
  `splittingFunction R a Q (faceHeight R a H Q) = g Q 0`.
- `GMFamily.splittingFormula` gives `f = ∑_Q cQ Q · g Q` on a dense open set: off finitely many
  hyperplanes, intersected with the regular sets of all weights and all `d'_Q`
  (`dPrime_paramProj` removes the projection to `𝔞_Q`). Both sides are continuous, so they are
  equal everywhere, and in particular at `0`.

## Sources

- J.-L. Waldspurger, *Endoscopie et changement de caractéristique : intégrales orbitales
  pondérées*, Ann. Inst. Fourier 59 (2009), 1753–1818, §4.7 (printed pp. 1783–1784), formula (4)
  on printed p. 1784 (PDF p. 33 of the retained file; literature id
  `waldspurger-2009-changement-integrales-ponderees`).
- J. Arthur, *An introduction to the trace formula*, §17, Lemma 17.4, printed pp. 97–98, in
  *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, AMS (2005)
  (literature id `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`).
- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, §6,
  Lemma 6.1, p. 33 (literature id `arthur-1981-trace-formula-invariant-form`).
