# Matching a stable Levi class from a single regular image

The ordinary orbital distributions, their stable sums and induction in
Arthur, *A stable trace formula I. General expansions*, §1, pp. 16–22,
(1.4), (1.6), (1.7), motivate the following geometric comparison. The
statement is derived for the parabolic integral on the height subgroup.

Write $I$ for a Levi induction and $D$ for its integration data. A lift
`I.LiftAt b i x` represents the ordinary Levi class $b$ on the tuple of
components associated to the global index $i$. Write $a$ for its image
in the ambient height subgroup by `Integration.inclusion`. For regular
stable classes $\delta$ of the Levi and $\epsilon$ of the ambient group,
`I.MeetsAmbient δ ε` requires one such lift of one member of $\delta$
whose image belongs to an ordinary orbit in $\epsilon$.

`LeviRegularMatchStatement` assumes `LeviStableImageStatement`,
`LeviRegularConjugacyStatement`, `LeviOrbitSeparationStatement`,
`RationalRadicalConjugationStatement`, `StronglyRegularRadicalStatement`
and `UnipotentRadicalCellsStatement`. Under `I.MeetsAmbient δ ε`, every
ordinary orbit $b$ of $\delta$ has a lift at some global index. There is a
unique injection $\phi$ to the ordinary orbits of $\epsilon$ with both properties
below for every lift of every $b$.

* $a u$ is conjugate to $a$ in the ambient height subgroup for **every**
  radical element $u$ at the given index.
* For any ambient ordinary orbital class $d$ and any $y$ in this ambient
  height subgroup, `D.OrbitMatch b d i x y` holds exactly when $d$ is the
  underlying class of $\phi(b)$ and $y$ is conjugate to $a$ in the height
  subgroup.

In particular, the image itself serves as the target representative. The
conjugacy condition on $y$ matters because the orbital class also permits
central translations. The statement does not specify the scale of the
induced orbital distribution.
