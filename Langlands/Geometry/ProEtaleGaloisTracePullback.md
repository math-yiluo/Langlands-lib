# Trace followed by pullback for a finite étale Galois covering

Let \(g:Y\to X\) be finite étale and surjective between separated finite-type
schemes over a field of prime characteristic different from \(\ell\). Let
\(\rho\) be a Galois action of a finite group \(\Gamma\) over \(X\). We work
with bounded constructible \(\overline{\mathbf Q}_{\ell}\)-complexes.

For \(M\) on \(X\) and an endomorphism \(s\) over \(g\),
`compactPullbackOverEndOfComp` first pulls \(R\Gamma_c(Y,g^*M)\) back along
\(s\). The composition isomorphism for upper star and the equality
\(g\circ s=g\) identify the coefficients \(s^*g^*M\) with \(g^*M\).
Properness of \(s\) follows from finiteness of \(g\) and \(g\circ s\).

`proEtaleGaloisTrace_comp_compactPullback` proves that trace followed by
pullback is the sum of `compactPullbackOverEndOfComp` for
\(s=\rho(a)\), \(a\in\Gamma\), assuming `GaloisActionUnitTransport`.

The proof first applies `derivedGaloisTrace_comp_derivedUnit` to the underlying
derived complex. Faithfulness of the bounded constructible inclusion and the
compatibility of the restricted unit give the same equality on bounded
constructible complexes. The isomorphisms \(Rg_!\simeq Rg_*\) and
\(R\Gamma_c(X,Rg_!-)\simeq R\Gamma_c(Y,-)\) identify the trace followed by
pullback with the compactly supported image of this norm. Additivity commutes
that image with the finite sum.

To identify a summand, the proof uses the hypothesis to express the action
as unit transport along \(s\). Naturality moves the unit and the
coefficient comparison through the direct images. The compatibilities
`boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp` and
`boundedConstructibleLowerShriekCompToPoint_assoc` then give the compactly
supported pullback along \(s\) and its coefficient comparison.
