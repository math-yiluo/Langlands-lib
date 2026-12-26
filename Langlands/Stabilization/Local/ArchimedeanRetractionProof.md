# Constructing the archimedean retraction

`ArchimedeanRetraction.retract` proves `ArchimedeanRetraction.Statement`:
the idèle class group of a number field retracts continuously onto the
multiplicative group at a complex place, with radius the square root of
the normalized absolute value. When $E/F$ is quadratic and the complex
place lies above a real place of $F$, the retraction can be chosen to
intertwine the nonidentity automorphism $\sigma$ with complex
conjugation. This is the
common extension procedure for the character argument in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.9, p. 1253.

Let $j$ be the single-place inclusion at the chosen complex place, and
$\nu$ the normalized idèle class absolute value. The proof separates the
radius $|z|$ from the phase $p(z)=z/|z|$. The homomorphism
$L(x)=\sqrt{\nu(x)}$ into positive real numbers, viewed as complex units,
satisfies $L(j(z))=|z|$ since $\nu(j(z))=|z|^2$, the local exponent at a
complex place being two. For any continuous character $f$ on idèle
classes with $f(j(z))=p(z)$, the formula
$$
r(x)=p(f(x)) L(x)
$$
gives a continuous retraction with the required radius. This is the
calculation in `assemble`.

For the unrestricted case, $K=\ker\nu$ is compact by
`NormOneIdeleClass.isCompact_ker_ideleClass`. It is Hausdorff because
the principal idèles are closed: the private lemma `closed_principal`
identifies them with the preimage of the closed principal adèles
(`principalAdeles_isClosed`) under the map from idèles to adèles, since a
principal adèle that is a unit comes from a nonzero field element. The
circle maps injectively to $K$ by `RealInversion.atComplex_injective`.
Extend its tautological character to a character on $K$ by
`CompactExtension.extend`, and compose with $x\mapsto x\,j(L(x)^{-1})$,
which takes values in $K$. On $j(z)$ this last map has value $j(p(z))$,
so the composite has the required restriction.

For $E/F$ quadratic and $w$ above a real place, $p(\bar z)=p(z)^{-1}$.
`RealInversion.globalize` thus gives $f$ with $f\circ j=p$ and
$f(\sigma x)=f(x)^{-1}$. The absolute value is invariant under $\sigma$,
so $L(\sigma x)=L(x)$, and the inverse of a complex number of modulus one
is its conjugate. Substitution gives $r(\sigma x)=\overline{r(x)}$.
