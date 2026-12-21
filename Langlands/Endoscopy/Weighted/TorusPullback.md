# Exact sequences for the auxiliary coordinates

For the comparison with the characters on the root fields in
Mœglin–Waldspurger I.2.2, consider two exact sequences of abelian
groups with action

$$
 1\to T_0\to P_0\to A\to 1,\qquad
 1\to A\xrightarrow{i} P\xrightarrow{q} T\to 1.
$$

`TorusSequence` requires a multiplicative section on geometric points.
For the second sequence with section $j$, `defect` takes values in $A$
and satisfies

$$
 i(D_\sigma(t))=\sigma(j(t))/j(\sigma t).
$$

The law $D_{\sigma\tau}(t)=\sigma D_\tau(t)D_\sigma(\tau t)$ follows
by applying $i$ and cancelling. The first sequence gives the same law
for $D^0$.

`Coordinates` relates the sequences to a complex $C=[U\to V]$ by
equivariant maps $c:T_0\to U$ killed by the differential and
$r:V\to T$ killing its image. `enlarge` constructs the
[triangular actions](TorusEnlargement.md) with
$L_\sigma=cD^0_\sigma$ and $R_\sigma=D_\sigma r$.

In the complex with $A$ adjoined in degree one, `projection` to
$[1\to P]$ takes $(v,a)$ to $i(a)j(r(v))$. The formula for $D$
gives equivariance. Suppose $p$ is fixed and $q(p)=r(v)$ is fixed.
Choose the unique $a$ with $i(a)=p/j(r(v))$. Then `fixed` gives
$\sigma(a)R_\sigma(v)=a$, the condition needed to lift a cycle with
point $v$. `projection_push` gives the cycle $(1,p)$ under projection.
