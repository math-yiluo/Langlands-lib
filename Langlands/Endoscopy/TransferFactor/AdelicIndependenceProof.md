# Proof of the comparison and rational normalization

`Langlands.Endoscopy.TransferFactor.Global.adelicIndependence` proves
`AdelicIndependenceStatement` with its stated geometric, cohomological and
global torus duality hypotheses. The source for the assertions is Langlands
and Shelstad, *On the definition of transfer factors*, §6.3, Lemma 6.3.B and
the paragraph following the definition of the adelic factor,
`langlands-shelstad-1987-definition-transfer-factors`.

The four hypotheses of the statement are named Library statements, and this
file does not prove them: `AdelicOrbitStatement`, the cohomological comparison
behind Lemma 6.3.B; `Stabilization.Elliptic.GlobalTorusTateNakayamaStatement`,
the normalized isomorphism of Kottwitz (1986), (2.1.1);
`AdelicTorusNaturalityStatement`, its functoriality for homomorphisms of tori,
Kottwitz (1986), Theorem 2.2; and `TorusVariationVanishingStatement`, the
annihilation direction of the torus calculation in Kottwitz (1986), §6,
(6.6.1). Beyond them the proof uses the hypothesis `IsRealization` of the
statement and the definitions and lemmas of `TransferFactor.Global`.

First the conjugacy part of `AdelicOrbitStatement` preserves the image
criterion. The main comparison concerns arbitrary values $z,z'$ for pairs
related by stable conjugacy in $H$ and adelic conjugacy in $G$. Write $y,y'$
for their single-torus classes and $\kappa,\kappa'$ for the restricted dual
points. `IsRealization.transport` gives an isomorphism $e$ of the two preimage
tori with $e^*\kappa'=\kappa$. The orbit statement transports $y$ to $e_*y$
at the second embedding for the original adelic element. Its variation clause
then shows that $y'(e_*y)^{-1}$ is a torus variation. Since $\kappa'$ is
locally liftable, `TorusVariationVanishingStatement` gives
$$
  1=\langle y'(e_*y)^{-1},\kappa'\rangle=z'z^{-1}.
$$
Here the proof uses `AdelicTorusNaturalityStatement` to evaluate the transported
class and the multiplicative equivalence in
`Stabilization.Elliptic.GlobalTorusTateNakayamaStatement` to evaluate the
quotient. This uses the torus kernel calculation described in the statement
page, following Kottwitz, *Stable trace formula: elliptic singular terms*,
§§2, 6, `kottwitz-1986-elliptic-singular-terms`.

Existence follows by taking a single-torus class, a dual embedding and the
value of that equivalence. Applying the comparison with identical arguments
gives uniqueness. Consequently the chosen values `d` agree. For adelically
conjugate elements outside the image locus they both vanish. Equality of the
denominators suffices for equality of `deltaA`, including its zero branch.

At any rational reference, the orbit statement supplies the identity class,
whose pairing is one. Thus every reference gives the same quotient. Finally,
a conjugation of the given element to a rational point produces a reference
with the original $H$-point. Its numerator and the original denominator both
equal one, proving the last assertion without a separate reference hypothesis.
