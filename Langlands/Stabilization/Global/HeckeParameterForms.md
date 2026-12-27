# The discrete trace and the stable form at a parameter

`HeckeParameterFormsStatement` applies the two comparisons of Arthur, *The endoscopic classification of representations*, §3.3, (3.3.14)–(3.3.15), p. 144, to the ordinary discrete trace used in §§3.4–3.5. See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §4.3, pp. 93–98. The following rearrangement keeps track of the proper terms even when the parameter occurs. It uses the embedding of each datum in the given system throughout.

Fix a twisted `SpectralExpansion`, the ordinary inputs of its diagram and `SimpleSites.Spectra` at the simple indices. Assume the display realization theorem and its laws. For a linear parameter \(\psi\), use the radius \(t(\psi)\) and the class \(c(\psi)\) simultaneously. The map for a simple index \(j\) is its transfer on classes. Write \(I_j\) for the component invariant form, \(S_j\) for the component of the residual stable form and \(M_j\) for `traceForm` at that index.

## The simple terms

`traceForm` is the linear trace of the integrated action compressed to the selected ordinary discrete isotypic summands. The trace class assertion comes from the ordinary model. `traceable` uses `isTrace_iff` to move back from the enlarged display to the original selection. `character_sum` gives the convergent sum of characters weighted by the dimensions of the multiplicity spaces.

`AtParameter` gives the trace and its level formulas, the character sum and stability of \(S_j\). On every admissible level it gives

\[
 I_j(f)= M_j(f)+L_j(f),\qquad
 M_j(f)+L_j(f)=S_j(f)+E_j(g).
\]

Here \(L_j\) is `HeckeLevi.remainder` on the enlarged display. For any family \(g\) matching \(f\) on the proper ordinary system, \(E_j(g)\) is the sum over its active indices with the ordinary endoscopic weights. `compare` applies the main and proper trace decomposition on that display. Uniqueness of the compression trace identifies its main term with \(M_j\). The second equality then follows from the proper class identity. In particular the difference \(S_j-M_j\) has value \(L_j(f)-E_j(g)\).

## Compatible families

Define \(D_j=S_j-M_j\) at simple indices and \(D_j=S_j\) at all other indices. `correction` implements this as a linear form. For every compatible family \(Y\) with common source \(f\), `Balance` gives

\[
 \sum_{j\ \mathrm{simple}}\iota_j M_j(Y_j)
   = I_\psi(f)-\sum_{j\in\operatorname{supp}(Y)}\iota_j D_j(Y_j).
\]

The sum on the left is expressed by `HasSum` with zero terms at the remaining indices. Evaluate the compatible family identity at the prescribed class and subtract on the finite support of \(Y\). The weighted traces vanish away from this support by linearity.

Under `Frames`, `CharacterComparison` gives irreducible models and identifies the pieces of each associated positive expansion with the weighted traces, extended by zero. The bounds and positivity use the spectral bounds and finite multiplicities of the frames. If such an expansion admits the regular localizations of `Localizes`, the product argument of Proposition 3.5.1 gives isolation. If its total vanishes on every compatible family, all selected sets are empty and the trace forms vanish. The comparison itself requires neither this vanishing nor exhaustion by parameters.
