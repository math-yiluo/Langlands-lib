# Lifting arithmetic Frobenius above a finite residue field

For the decomposition group argument at the split place in HD §16.6.2,
let \(R\) be integrally closed with fraction field \(F\), and let
\(\Omega/F\) be Galois, possibly infinite. Write \(B\) for the integral
closure of \(R\) in \(\Omega\). Given a surjective ring map \(r:R\to K\)
to a finite field, `exists_residue_frobenius` gives a map
\(\varphi:B\to\overline K\) extending \(r\) and an automorphism
\(\sigma\in\operatorname{Gal}(\Omega/F)\) with
\[
 \varphi(\sigma x)=\varphi(x)^{|K|}\qquad(x\in B).
\]
`IsResidueFrobenius` packages the extension condition and this equation.
It fixes the arithmetic convention for Frobenius on the residue field.

Choose a maximal ideal \(Q\) of \(B\) above \(P=\ker r\) by lying over.
For the discrete topology on \(B\), stabilizers of elements are open by
algebraicity, so the Galois action is continuous. Its invariants are the
image of \(R\) by infinite Galois theory and integral closedness. These
two arguments also occur in
`Langlands.Henniart.Laumon.exists_separableClosure_equiv_at_place`.
Here they allow the use of
`Ideal.Quotient.stabilizerHom_surjective_of_profinite` to lift arithmetic
Frobenius of \(B/Q\) over \(R/P\) to an element stabilizing \(Q\).
Identify \(R/P\) with \(K\), embed the algebraic extension \(B/Q\) into
\(\overline K\), and compose with the quotient map. The desired equation
follows from `Langlands.Galois.FiniteField.arithmetic_apply`.
