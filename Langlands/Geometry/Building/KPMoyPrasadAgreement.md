# Agreement of the two specified Moy–Prasad homomorphisms

`MoyPrasadAgreementStatement` states Kaletha–Prasad Theorem 13.5.1(3).
When the weakly induced torus alternative and the integer-shift
alternative both hold, the product homomorphism equals the congruence
homomorphism over \(K=F^{\mathrm{ur}}\) and over \(F\). Over \(K\)
the equality holds for all homomorphisms satisfying
`IsMoyPrasadProductHom` and `IsMoyPrasadCongruenceHom`. The second
predicate allows any admissible pair of smooth starting models.

The explicit input `MinimalCongruentMoyPrasadAgreementStatement` is
the torus agreement in Proposition B.10.16. In the integer-shift
range \(r=r_0+n\), the depth assumptions give
\(n=\lfloor r\rfloor\) and \(1\le r\le s\le r+\lfloor r\rfloor\),
so the torus input applies to the inclusion \(T\hookrightarrow G_K\).
In the proof of Theorem 13.5.1, the naturality of Proposition A.5.19
for this inclusion and the root inclusions supplies equality on the
torus and root factors. These factors generate \(G(K)_{x,r}\).

Over \(F\) the two specifications use the same chosen lift.
`MoyPrasadModelStatement` supplies the models defining `P.moyPrasadLie`.
The comparison over \(K\) and the compatibility squares with scalar
extension give equality of the homomorphisms in
`P.BaseMoyPrasadHom`. With the surjectivity and kernel formulas for
the two homomorphisms, the equality gives the agreement of the
isomorphisms on depth quotients.

Source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 13.5.1(3) and the last paragraph of its proof (printed p. 476,
PDF p. 507), with Propositions A.5.19 and B.10.16. The retained book
is `kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
The 1 November 2024 corrections have no entry for Theorem 13.5.1.
