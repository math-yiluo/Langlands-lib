# Central action of a determinant twist along the base field

`Langlands.Endoscopy.CoTempered.DetTwistScalarStatement` gives the scalar
calculation for the tempered implication of Casselman's criterion in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv 2410.13504v3,
Appendix C.1, pp. 165–167, especially Theorem C.1.3 on p. 167, as used
for Lemma 7.2.3 on p. 125. The source is `agikms-2410-13504-v3-pdf`
(SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## Statement

Let $F$ be a nonarchimedean local field and $E$ a finite extension with
the $F$-module topology. The topology of `T : LocalFieldData E` must agree
with this topology, also used to form smooth representations of $GL_k(E)$.
Let `L : ClassicalLevi E P` provide coordinates $M\simeq GL_k(E)\times H$
with $k>0$. Let $\rho_0$ be irreducible, supercuspidal and unitarizable,
and let `IsDetTwist` identify $\rho$ with $\rho_0|\det|_E^s$ for $s\in\mathbb R$.
For any smooth $\tau$ of $H$ take the external tensor in these coordinates,
exactly as in `ClassicalLevi.Occurs`.

For each $t\in F^\times$ and $m\in M$ with coordinates $(tI_k,1)$, there is
one complex scalar $z$ acting on the entire tensor by the action of $m$, with

$$
 |z|=|t|_F^{[E:F] k s}.
$$

Here $tI_k$ uses the algebra map to $E$. The statement asks for a scalar
at each such point and makes no irreducibility assumption on the tensor.

## Relation to the criterion

Theorem C.1.3 uses the exponent of a central character over $E$. In this
specialization the unitary central character contributes norm one and
$\det(aI_k)=a^k$ contributes the exponent $ks$. Evaluation along the
$F$-scalar cocharacter multiplies that exponent by $[E:F]$, since the
residue-normalized absolute values satisfy $|t|_E=|t|_F^{[E:F]}$. This
explains the derived formula for both $E=F$ and quadratic $E/F$. The
calculation also makes sense in arbitrary finite degree. The identity
coordinate of $H$ eliminates any contribution from its central directions.
Occurrence in a Jacquet module and the cone inequality are separate inputs
to the application of this formula.
