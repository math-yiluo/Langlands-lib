# Proof of the transfer laws for spectral labels

`Langlands.Stabilization.Spectral.labelTransferLaws` proves
`LabelTransferLawsStatement` of the module
`Langlands.Stabilization.Spectral.LabelTransferLaws`. The statement concerns
the relations of `AdelicLabelTransfer`, which formalize Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.5.3, p. 1208.
Each assertion is proved by a separate lemma of this module, and
`labelTransferLaws` assembles them.

## Infinitesimal characters

`InfinitesimalRestriction.existsUnique_iff`. By definition `R.Related ν' ν`
means that some character \(\psi\) of the specialized algebra `R.Q` satisfies
\(\nu' = \psi\circ\) `R.specialize` and \(\nu = \psi\circ\) `R.pull`.

- If \(\nu'\) has a unique image, the character \(\psi\) relating \(\nu'\) to
  this image gives the factorization \(\nu' = \psi\circ\) `R.specialize`.
- Conversely, for such a \(\psi\) the character \(\psi\circ\) `R.pull` is
  related to \(\nu'\) through \(\psi\). If \(\nu\) is related to \(\nu'\)
  through a character \(\varphi\), then \(\psi\) and \(\varphi\) agree after
  composition with `R.specialize`. Every point of `R.Q` has a preimage under
  `R.specialize` (`R.onto`), so \(\psi = \varphi\) and
  \(\nu = \psi\circ\) `R.pull`.

## The spherical image

`SphericalTransfer.pullback`. Let \(c\) be an image of \(c'\), witnessed by
families \(p'\) and \(p\) that realize \(c'\) and \(c\) and match at every place
outside \(V\). Fix a place \(v\) outside \(V\) and outside `T.bad`. By
`AdelicLevels.Realizes.single`, the single-place values of \(c\) and \(c'\) at
\(v\) are the Satake evaluations `U.eval v (p.value v hv)` and
`U'.eval v (p'.value v hv)`. The two Frobenius classes match at \(v\), so the
local Satake identity `HeckeTransfer.satake` writes the value of \(c\) at
\(g\) as the sum over the finite linear combination `T.pull v h g` of each
coefficient times the corresponding value of \(c'\).

`AdelicLevels.Realizes.ext_char`. Let \(c\) and \(d\) be outside characters
realized by families \(p\) and \(q\), with the same single-place values at
every place outside \(V\). By `single` the Satake evaluations of \(p\) and
\(q\) then agree at each such place. By `Realizes.product`, \(c\) and \(d\)
take equal values on every double coset `doubleCoset (K.away V) g`, as
products (`finprod`) of equal factors. The double cosets span the Hecke
algebra (`span_doubleCoset`), so `LinearMap.eqOn_span` gives \(c = d\).

`SphericalTransfer.unique`. Let \(c\) and \(d\) both be images of \(c'\). A
place outside \(V\) is outside `T.bad`, since `MatchesOutside` contains
`T.bad ⊆ V`. At such a place the pullback formula, applied to \(c\) and to
\(d\), gives both values as the same combination of values of \(c'\). So \(c\)
and \(d\) have the same single-place values outside \(V\), and `ext_char`
gives \(c = d\).

## Restriction and global classes

`MatchesOutside.restrict`. Let \(V\subseteq W\). The inclusion `T.bad ⊆ V`
gives `T.bad ⊆ W`. The restricted families take at a place outside \(W\) the
values of the original families at this place, which lies outside \(V\), and
these values match.

`MatchesOutside.transfer_class`. By the graph property of
`HeckeTransfer.transfer` it suffices to prove `T.Related a' a`. Take \(V\) as
both omitted sets and \(p'\) and \(p\) as representatives of \(a'\) and
\(a\). At every place outside `T.bad` and outside \(V\), the pointwise
condition of `MatchesOutside` gives matching. This holds at all places, hence
on a cofinite set, which is the condition `HeckeTransfer.Matches`.
