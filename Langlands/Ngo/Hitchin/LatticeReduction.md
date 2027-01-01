# Simultaneous lattice reduction

In the proof of Proposition 4.15.1, pp. 85–86 of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, the same lattice acts by
translations on a local Picard group and on a local Springer fibre.
After reducing both by this lattice one still needs an action on the
quotient and a map to the global factor. `LatticeReduction` derives
these maps from represented fppf quotients, using the group scheme
formulation of `Counting.LatticeActionProof`.

Over a field $K$, let $G,Q$ be commutative group schemes, $G$ act on
$X$, and $D\hookrightarrow G$ be a `Counting.DiscreteSubgroup`, an
étale subgroup with torsion-free geometric points. The data require a
homomorphism $q:G\to Q$ and a map $p:X\to Y$ representing the fppf
sheaf quotients by $D$ on both factors. For $G$ the action of $D$ is
left translation. These are coequalizers in sheaves, with no choice of
sections of either projection.

`residualAction` descends the action to $Q$ on $Y$. By `reduce_act`,
$p(gx)=q(g)p(x)$ on every test scheme. This uses the descent argument
in `Counting.LatticeActionProof` for arbitrary fields. Suppose that a
gluing homomorphism $f:G\to E$ to a group scheme is trivial on $D$ as a
morphism. For any two lifts of a point of $Q$, the orbit sieve gives a
local translation relating the lifts. Triviality of the restriction
makes their images under $f$ equal. The resulting factor through $q$
preserves multiplication, as one sees by successively lifting the two
factors on fppf covers. `glue` is this homomorphism $Q\to E$, and
`project_glue` computes its composite with $q$.

When $K$ is algebraically closed, any covering sieve of the identity
test contains the identity. A nonempty member locally of finite
presentation has a closed point rational over $K$, giving a section.
Applying this to the image sieves proves `project_surjective` and
`reduce_surjective` on $K$-points. Applying it to the orbit sieves
proves `kernel_iff` and `reduce_eq`. The kernel of $q$ on points is the
image of $D(K)$, and two points have the same image under $p$ exactly
when a member of $D(K)$ relates them.

The construction assumes representability of both quotients and the
indicated triviality for descent to $E$. For a framed Picard target the
latter requires triviality with the frame. The description of the
fibres allows stabilizers.
