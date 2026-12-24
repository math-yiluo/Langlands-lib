# Residue monodromy on a direct sum of stalks

Let $U$ have Noetherian underlying space and $b\in U$. For a condensed
$\overline{\mathbf Q}_\ell$ module $N$ on $U$, `residueRepresentation`
is the unique representation of the residue Galois group defined by
[transport of germs](../../AlgebraicGeometry/CondensedQbarGaloisProof.md).
`residueRepresentation_apply` identifies its operators with
[section pullback](FieldGerm.md). `residueRepresentation_map` expresses
naturality for any morphism of modules on $U$.

Suppose the degree $m$ ordinary stalk of a perverse sheaf $K$ is
identified with $\bigoplus_n D_n$ by $e$. Assume its $n$-th coordinate
is induced by a sheaf map $p_n:H^m(K)\to N_n$ followed by a linear map
$f_n:(N_n)_{\bar b}\to D_n$. Let $\rho_n$ be representations of a
group $G$ on $D_n$, and let $\varphi:\Gamma\to G$ be a homomorphism.
`RealizesResiduePull.of_projections` proves the
[ordinary stalk criterion](ResidueCaps.md) for the restricted direct
sum provided that each residue automorphism $\sigma$ admits a single
$\gamma\in\Gamma$ such that $f_n$ carries the action of $\sigma$ to
$\rho_n(\varphi(\gamma))$ for all $n$. Indeed naturality moves the
action past each $p_n$, after which the given equations apply.

In `RealizesResiduePull.of_stalk_projections` the $N_n$ are themselves
ordinary cohomology sheaves in one degree of a family of perverse
sheaves on $U$, with their own residue actions. Then $f_n$ can be the
identity and $\gamma=\sigma$ works for every $n$. This provides the
monodromy input for lifting operators when the stalk decomposition is
given by such projections. It does not assert semisimplicity of these
representations.

These are auxiliary consequences of naturality for the generic
representation argument of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §7.7, proof of Proposition 7.7.4.
