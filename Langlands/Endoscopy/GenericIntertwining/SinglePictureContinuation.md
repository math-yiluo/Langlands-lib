# A single compact picture for meromorphic continuation

`SinglePictureContinuationStatement` reduces the p-adic continuation input
of AGIKMS, arXiv:2410.13504v3, §1.7 and Appendix A.6, to one common
compact picture and one system of quotient measures. This is a derived
criterion for the same-Levi operators used in Proposition 1.7.2. It does
not establish convergence or continuation in the initial picture. The
archimedean case is separate.

Let $G$ be a locally compact, Hausdorff, second countable nonarchimedean
group with standard parabolic decompositions `std` whose parabolics are
closed and whose Levi projections are continuous. Fix the standard Levi
$M$ of `std i`, a complex representation $\pi$ of $M$, a continuous
homomorphism $H:M\to\mathbb Z^n$ and a real $q$. Use the twists $\pi_s$
of `unramifiedTwist π H q` for $s\in\mathbb C^n$. Let $S$ be
`parabolicsWithLevi std M`.

Suppose $K_0$ is a compact open subgroup with $G=P_QK_0$ for each $Q\in S$.
Fix Borel measurable structures and measures $\nu_{Q,Q'}$ on the quotients
$(N_Q\cap N_{Q'})\backslash N_{Q'}$. For $Q,Q'\in S$ require these measures
to be nonzero, finite on compact sets and invariant under right translation
by $N_{Q'}$. Assume given a family of intertwining operators $J_s$ on the
induced representations of $\pi_s$ satisfying both conditions below.

* `MeromorphicOn` holds on $S$ in the compact picture of $K_0$.
* `RealizesOn` holds on $S$ for $\nu$. Each pair admits its own nonempty
  open set where the operator is given by the corresponding integral.

Then `HasUnramifiedContinuation std i π H q` holds. For **every** common
Iwasawa compact open subgroup and **every** such system of measures, there
exists a family satisfying these two conditions.

The criterion comes from the compact description in `UnramifiedContinuation`.
Restricting an Iwasawa height to a second compact subgroup gives finitely
many levels, so a flat section can be expanded in the other compact picture
with entire coefficients. The measure comparison comes from uniqueness of
right Haar measure after lifting the quotient measures. Each pair can have
its own positive scaling factor. This comparison imposes no compatibility
among the measures for different pairs and gives no product identity.
