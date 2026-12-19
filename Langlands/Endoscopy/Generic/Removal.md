# The generic packet inputs to D.2.1

This is the connected case of the packet specialization in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, Remark D.0.1 and §§D.1–D.2,
pp. 180–182. It isolates the use of the two lower genericity assumptions
in the scalar removal argument of D.4.

In the notation of D.2, take $P$ to be the proper parabolic, $q$ its
Levi quotient with Levi $M$, $\delta$ the normalizing character and
$w_M$ the Whittaker datum induced by $w$. Take $\phi$ to be the image of
$\phi_M$ under the Levi embedding. Use a representative $u$ in the
parameter centralizer of the normalizer class, the associated Weyl
action $W$ on $M$, and the endoscopic packet $D$ for the image of $u$.
The operator family $T$ in the application is the pairing times the
normalized intertwining operator on each fixed induction. These
identifications explain the use of the inputs. The scalar calculation
works for any such data satisfying the displayed hypotheses and does
not construct the parabolic, Weyl action, or normalized operators.

`RemovalStatement` takes D.1.1 on the Levi in the form
`SmoothConjecture wₘ Qₘ`. For the endoscopic packet it takes
`D.LowerStrong`, allowing the labeling to vary with the datum. The
stable weights are the identity traces `D.stable`. There is no ambient
packet hypothesis. The occurrence family comes from the direct sum
splittings of the induced representations indexed by Weyl-fixed Levi
members.

The remaining hypotheses exhibit the geometry for Whittaker heredity,
smoothness, multiplicity one on the Levi, Weyl stability of the Levi
generic member, admissibility and splittings, the action on the generic
constituent, and a normalized `RegularTest` using the given Haar measures.
Assume proportionality on matching tests with scalar $c$ multiplying the
operator distribution. The conclusion is $c=1$, equality of the two
distributions on matching pairs, and a nonzero test where the operator
distribution is one. This uses neither ECR2 on the ambient group nor the
full intertwining relation as input. The disconnected case of Remark
D.2.2 needs a separate comparison.
