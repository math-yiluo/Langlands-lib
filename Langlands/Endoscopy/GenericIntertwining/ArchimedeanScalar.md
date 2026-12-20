# The scalar comparison over the real and complex numbers

`ArchimedeanScalarStatement` is a conditional form of the scalar calculation
in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Appendix A.6, proof of Lemma A.6.1, pp. 153–156. It concerns the scalar
multiplying left translation. The operator statement and the construction
of the classical groups' parameter data are separate questions.

## Geometric and representation inputs

`ArchimedeanLift.Action` takes two paths in the sense of `LiftScalar.Path`,
one for dual weights and one for reduced relative roots. A returning index
starts positive, becomes negative and then becomes positive again. On each
dual weight the data include an actual continuous Weil representation $V_β$
and a pinned representation $P_β$, both with carrier in `Type 0`. For each
returning weight an intertwiner $V_β^\vee\simeq V_{-β}$ is required.

An injection $e:X\to T$ models the split central cocharacters in the
absolute lattice. It sends $x$ to the sum over the given coroot set and
sends the weight cocharacter for $β$ to the sum over the exact fibre of $β$.
All the given coroots map into returning weights. At $u=-1$ over $\mathbb C$
or $u=j$ over $\mathbb R$, `LiftScalar.LeviPart` requires that $V_β(u)$ be
the product of an action triangular with diagonal $t(α)$ over that fibre
and the transported $P_β(u)$. Here $t$ is the given torus character on $T$.

`Action.Refines` assumes a matrix of classes in the exact Grothendieck
group of continuous Weil representations. Its row sums are the classes of
$P_β$ and its column sums are the pinned classes of the returning reduced
roots. In the following table $1$ in the class column means the trivial line,
$p$ is the class of the induction of the trivial complex character to the
real Weil group and $λ$ is `complexRealLambda`.

| Local rank one | Pinned class | Factor |
| --- | --- | --- |
| Split over either field | $1$ | $1$ |
| Restriction from complex to real | $p$ | $λ$ |
| Real unitary | $1+2(p-1)$ | $λ^2$ |

The unitary row uses the virtual difference $p-1$ for the component
character in the source's decomposition, including the double root. The
class column is independent of scale, so the real refinement uses unit
scales. Opposite returning reduced roots must have the same type.

## Conclusion

Given block presentations, one can choose presentations $Q_β$ unchanged
except at the negatives of returning weights, where they use the inverse
blocks of the corresponding positive presentations. The choice works for
all additive character scalars $a$ and positive Haar scales $c$ with
$c=\|a\|$ over $\mathbb C$ or $c^2=|a|$ over $\mathbb R$. For each step
and their composite take the product of the $Q_β$ epsilon factors at $1/2$
over the inverted dual weights divided by the product of the rank-one
factors over the inverted reduced roots. As in `LiftScalar.Factors`, the
second inversion set is pulled back to the initial indices. The three
multipliers satisfy
$$
 F_{\rm first} F_{\rm second} = F_{\rm direct}\, t(e(x)).
$$
This assertion does not require or prove independence under all choices of
block presentation. Identifying $t(e(x))$ with the desired central character
value on an actual Levi representation is an additional step.
