# Stable evaluation of the source constant term

`StableSourceConstantStatement` gives the compatibility needed to use
constant terms in the stable splitting formula of Arthur, *On the transfer
of distributions: weighted orbital integrals*, §6, pp. 55–56, (6.3).
The geometric ingredients are the stable sum and Levi restriction in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4, p. 34, and I.3.1, p. 57. The statement is a deduction
for stable sources on both sides of a source Levi inclusion.

Let the base be a nonarchimedean local field of characteristic zero.
Take `SourceLevi X M`, the laws `DescentLaws` defining the normalized
constant term \(c\) on orbital quotients, and `StableSource` data on
\(X\) and \(M\). These data include quasi-split groups with geometrically
inner twists and trivial orbital characters. Use the identity twist in
the ordinary case. Each stable row sums the normalized orbital
evaluations over rational representatives of the stable class with
coefficient one. The source restriction uses compatible measures and the
normalizations in `SourceLevi.eval`.

For a strongly regular Levi point \(p\) with strongly regular ambient
image \(j(p)\), and an ambient orbital quotient test \(f\),
\[
 s_p(c f)=r_{j(p)}(f),
\]
where \(s,r\) are the Levi and ambient stable rows. Moreover \(cf\) lies
in the common kernel of **all** Levi stable rows exactly when the
right side vanishes for every such \(p\). Thus \(c\) sends the ambient
stable kernel into the Levi stable kernel, and its transpose sends the
annihilator of the latter into the annihilator of the former. This yields
`StableInputs.ConstantStable` for every system of stable inputs with
this inclusion. No stability of weighted orbital integrals is assumed.
