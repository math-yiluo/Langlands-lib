# Extracting the torus part of a matched reflection lift

Write $n=x(1)y(-1)x(1)$ for a lift in `Chart.IsRootLift` and $D$ for
the coroot. The scale $c$ is chosen so that the tangent of $u\mapsto x(cu)$
is the specified root vector. Define the normalized word by
$$N(c)=x(c)y(-c^{-1})x(c).$$

The calculation applies `rankOne_scaled_word` to the given opposite root
maps. The rank-one Gauss relation is applied to scalar sections, and the
coroot acts on the positive parameter by the square because the root-coroot
pairing is two. Specializing to affine points gives $N(c)=D(c)n$.
Torus equivariance gives $tnt^{-1}=N(\alpha(t))$ for the root $\alpha$.
Combining the identities yields
$$nt=D(\alpha(t))^{-1}tD(c)^{-1}N(c).$$

`Chart.IsRootLift.factor` transports this equality through base change and
conjugation to chart coordinates. `Chart.MatchedTorus.adjust` shows that the
new torus parts match whenever the previous torus points and the two scales
match. Indeed every character takes on a coroot point the integer power
specified by the pairing in the common datum. The argument works for each
root in the subsystem.
