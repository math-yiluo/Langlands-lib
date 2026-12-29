# Central normalization for the conjugate pinned twist

Let \(E/F\) be a finite extension of a number field, \(\sigma\) an
\(F\)-automorphism with \(\sigma^2=1\), and \(n>0\). Put
\(G=\operatorname{Res}_{E/F}\mathrm{GL}_n\). On \(G(F)=\mathrm{GL}_n(E)\)
the twist is
\[
  \theta(g)=J\,{}^t\!\sigma(g)^{-1}J^{-1},
  \qquad J_{i,n-1-i}=(-1)^i
\]
with zero-based indices and all other entries of \(J\) zero.

`HeckeWeilPowerStatement` assumes `IsAffineHom` for the structure map
of \(G\), an adelic twist `T` whose scheme automorphism is
`HeckeWeilPower.twist`, an adelic discrete model `M` for `T`, and Hecke
data `D` with `D.θ` equal pointwise to the adelic action of `T.theta`.
It asserts both of the following.

* For \(z\) in the image of the rational points of the canonical split
  central torus, \((\theta(z)z)^n=1\).
* On the canonical positive adelic centre the action is inversion.
  The invariant height space `M.A` is subsingleton. The intersection of
  `D.X` with that centre is trivial. If `D.X` lies in that centre then
  `D.X` itself is trivial and `D.χ` is identically one.

## The scheme and its matrix coordinates

On an \(F\)-algebra \(R\), `tensor` identifies \(G(R)\) with matrices
in \(\mathrm{GL}_n(E\otimes_F R)\). The action uses
\(\sigma\otimes 1_R\) followed by `pinnedMatrix`. Both operations
commute with change of \(R\). Their composite squares to the identity
since the pinned operation commutes with the ring automorphism.
`AffinePointComparison.iso` realizes this natural involution by an
isomorphism of group schemes. Specializing by \(E\otimes_F F\simeq E\)
gives `coordinates_twist`.

The determinant used here is an \(E\)-character of \(G_E\). It is
obtained by composing Weil evaluation \(G_E\to\mathrm{GL}_{n,E}\)
with the ordinary determinant. `evaluation_extend` compares evaluation
after scalar extension with tensor specialization on rational points.
This gives `determinant_eval`. Together these calculations supply the
two matrix identities in `HeckeCentralPower.matrix`, yielding `killed`
and its transport `killed_of_eq`. The positive exponent is precisely
the input for `HeckeCentralPower.comparison`.

## Relation to the twisted comparison

This is a derived central calculation for Arthur, *The Endoscopic
Classification of Representations*, §3.2, pp. 136–137, and for the
quadratic extension with nontrivial conjugation in Mok,
arXiv:1206.0882v5, §4.2, pp. 88–90. It concerns the height variable
of Mœglin–Waldspurger, vol. 2, X.5.1, pp. 1204–1206. The intersection
assertion does not exclude other central subgroups outside the
positive split centre. No spectral stabilization is assumed here.
