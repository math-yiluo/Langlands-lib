# Proof of the two hyperspecial intersection equalities

`leviIntersection` proves `LeviIntersectionStatement` for the twisted
Levi pair of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.3, p. 142. The proof applies `integralFixed` twice, once to each
original model, and constructs the map between the resulting models.

Let $\eta=x\delta$, where $x\in K_M$. Write $\alpha$ and $\beta$ for
the adjoint actions on $G$ and $M$. The inclusion $m$ intertwines
the actions of $\delta$ by the model data, and those of $x$ by
naturality of inner automorphisms. A prime-to-$p$ exponent $n$ of
$\eta$ kills $\alpha$ by `CentralizerModelReduction.adjoint_pow_eq_one`.
Intertwining powers and cancelling the monomorphism $m$ gives
$\beta^n=1$. The bound passes from $G$ to its closed subgroup $M$.

`integralTwistedAction` lifts the conjugating point to an integral
section and composes its inner automorphism with the given model
automorphism. Thus both $\alpha$ and $\beta$ extend integrally.
The ambient fixed group is supplied with the point, and
`exists_smooth_fixed` gives a smooth affine fixed group for $\beta$.
Taking the two identity components $D$ and $L$, `integralFixed`
gives the reductive models $N,R$ and their closed immersions into
the original models, with the corresponding intersection equalities.

The composite $L\to M\to G$ factors through the full fixed group of
$\alpha$ by intertwining. Since $L$ is connected, it factors further
through $D$. Call the resulting map $f$. On the models the composite
from $R$ to the original model of $G$ extends the composite through $f$.
The closed immersion from $N$ into that model therefore gives a lift
from $R$ to $N$ by `CentralizerModelReduction.exists_hom_of_isClosedImmersion`.
Finally $K_M=m^{-1}(K)$ and commutativity on generic fibres identify
$R(\mathcal O_F)$ with $f^{-1}(N(\mathcal O_F))$.
