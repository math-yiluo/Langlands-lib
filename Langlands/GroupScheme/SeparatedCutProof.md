# Equivariance of the canonical separated cut

`Langlands.GroupScheme.SchemeAction.separatedCut` proves
`SeparatedCutStatement` for a finite type scheme $X$ over a field $k$.
Every $k$-group scheme acting on $X$ preserves the canonical separated
open. If the group is smooth, the action restricts to any given reduced
closed immersion with image the complement.

## Two pullback squares

Work first over a scheme $S$. Write $q:X\to S$ for the structure map,
$a:G\times_S X\to X$ for the action, and $p_1,p_2$ for the projections.
The map
\[
  e(g,x)=(g,gx)
\]
is an automorphism of $G\times_S X$ over $S$ with inverse
$(g,x)\mapsto(g,g^{-1}x)$. In `isPullback_action_fst` the two inverse
identities follow by comparing projections and using naturality,
multiplication and identity for the action. Since $p_1 e=p_1$ and
$p_2 e=a$, the pair $(p_1,a)$ presents the same fibre product as
$(p_1,p_2)$.

Write $U_f$ for `stableSeparatedOpen f`. When $G\to S$ is universally
open, `isInvariantOpen_stableSeparatedOpen` applies
`stableSeparatedOpen_eq_preimage` to both pullback squares to obtain
\[
  a^{-1}(U_q)=U_{p_1}=p_2^{-1}(U_q).
\]
This is precisely `IsInvariantOpen`. For $S=\operatorname{Spec} k$,
Mathlib supplies universal openness for any morphism to this integral
one-point scheme. In particular this step uses no smoothness of $G$.

## Restricting to the complement

`exists_action_on_reduced_compl` works over $S$ for any invariant open
$U$, a smooth $G\to S$ and a closed immersion $i:Z\to X$ with reduced,
locally Noetherian source and image $X\setminus U$. Consider the map
\[
  m:G\times_S Z\to X,\qquad (g,z)\mapsto a(g,i(z)).
\]
Applying `IsInvariantOpen.mem_act_iff` on this product shows that a
point maps into $U$ under $m$ exactly when its projection to $Z$ maps
into $U$ under $i$. Thus the image of $m$ lies in the image of $i$.

Smoothness makes $G\to S$ flat and geometrically reduced, the latter by
`SmoothReducedProof.geometricallyReduced_of_smooth`. Hence $G\times_S Z$
is reduced by the base change instance for reduced locally Noetherian
$Z$. Now `FiniteIndexTransfer.exists_lift_of_range_subset` factors $m$
through $i$. The factor $f:G\times_S Z\to Z$ is over $S$ because $i$
and $m$ are. Precomposition with any pair of test morphisms $(g,z)$
gives $i(f(g,z))=a(g,i(z))$. Cancelling the monomorphism $i$ reduces
the identity and multiplication laws for $f$ to those for $a$.
`schemeActionOfPointLaws` builds the action with this morphism, so the
same equality proves equivariance on every test scheme.

Finally, over $k$, the composite $Z\to X\to\operatorname{Spec} k$ is
locally of finite type because $i$ is a closed immersion and $X$ is of
finite type. This gives the required local Noetherianity of $Z$.
