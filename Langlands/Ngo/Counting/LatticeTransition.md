# The kernel acting on a lattice refinement

`LatticeTransitionStatement` states a geometric ingredient for the
canonical isomorphism in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 8.1.13, p. 140. It concerns the refinement in the
comment after Hypothesis 8.1.9, p. 139. It does not prove the comparison
or make a cohomological assertion.

Let $G$ be commutative and locally of finite type over a finite field.
For discrete torsion-free subgroups $L'\subseteq L$ of finite relative
index, suppose the group quotients $q':G\to Q'$ and $q:G\to Q$ are
represented and locally of finite type. There is a unique homomorphism
$f:Q'\to Q$ with $fq'=q$. It is finite, étale and surjective. The
induced homomorphism $u$ on geometric components is surjective. Projection
to components is injective on $\ker(f)(\bar k)$ and has image $\ker(u)$
there.

Let $G$ act on a locally finite type scheme $X$ with quasi-compact
geometric stabilizers. Given represented orbit quotients $Y',Y$ with
their descended actions, the comparison $r:Y'\to Y$ commuting with the
projections from $X$ is equivariant over $f$. The condition
`IsKernelTorsor` says that $r$ is étale and surjective and that for
every test scheme the kernel preserves the fibres and acts simply
transitively on each nonempty fibre of sections.

Indeed, locally lifting along $X\to Y$ identifies the fibre of $r$
with a translate of $L/L'$. The analogous description for translation
on $G$ identifies this group with the kernel of $f$. Since both
quotients preserve the neutral group, the geometric kernel maps
bijectively to the kernel on components. This is why the group acting
on the fibres is the one relevant to descent of component characters.
