# Completing the second elliptic basis

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.5, pp. 435–437, establish (5) by comparing two systems of traces on one infinitesimal character block at a time. `PW.Blocks.RenardSpanningStatement` gives the linear and analytic implication used there.

Suppose the elliptic distributions form a complex inner product space $V$ with `Blocks` data $D$ and orthogonal coordinates $a$. Thus $V$ has a basis $a_i$ in pairwise orthogonal finite dimensional blocks $V_x$, with a size assigned to each block. Let $b_j$ be nonzero orthogonal vectors in their prescribed blocks $V_{\ell(j)}$, taking only finitely many norms. These are the properties needed of the Renard family after placing it in $V$.

Let $A$ be `CompactTransfer.Tests`. For a distribution $v$ and an imaginary parameter $z$, let $\operatorname{tr}(v,z)$ be a complex linear functional on the tests, linear also in $v$. Take a family of linear functionals `proper` indexed by a type $P$ and a linear map `proj` to a complex vector space $Q$. In the application these are traces induced from proper Levis and passage to the invariant quotient. Only the following hypotheses are used.

* `Coordinates.RealizesBlocks` means that every Paley–Wiener family supported on the rows of one block is realized on the $a_i$ at all imaginary twists by a test with finitely many left and right compact types, with every `proper` value zero.
* All $a_i$ traces at imaginary twists vanish on the kernel of `proj`.
* If a test with finitely many left and right compact types has all `proper` values and all $b_j$ traces at imaginary twists zero, then its image under `proj` is zero.

Then $\operatorname{span}\{b_j:\ell(j)=x\}=V_x$ for every $x$. Moreover there are `Coordinates` for $D$ with exactly the vectors $b_j$ and labels $\ell(j)$.

For the derivation, a vector $v$ in one block orthogonal to the proposed span there is orthogonal to all $b_j$. Multiply the linear form $\langle v,\cdot\rangle$ by a scalar Paley–Wiener function equal to one at zero. The family on the $a_i$ is supported on this block. The three hypotheses force its value at zero to vanish on every distribution, including $v$. This proves spanning by finite dimensional orthogonal projection, and orthogonality gives independence. This formulation leaves the representation-theoretic inputs, including single-block realization from the compact-type finite Paley–Wiener theorem and injectivity from Renard's theorem, as hypotheses.
