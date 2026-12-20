# Generic members in finite Levi coordinates

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Appendix D.2, pp. 181–182, uses a unique
generic inducing member with trivial pairing before using heredity for
induction. `LeviGenericMemberStatement` gives a tensor product step in this
argument for a family indexed by the residual members. It extends the
binary genericity calculation of `Generic.ProductStrongStatement` to a
finite family with a distinguished residual factor and retains the
Whittaker space itself.

## Cycle factors

Let $\pi$ have a nonzero Whittaker functional spanning the functional space
for $(N,\chi)$. On $n+1$ copies take `cycleSubgroup` and `cycleCharacter`,
the product subgroup and the product character. Any representation
equivalent to the external tensor power has Whittaker dimension one,
including when $n=0$. This assertion concerns the underlying representation
and does not require a choice of intertwiner.

## The residual coordinate

Let $\alpha$ identify $M$ with the finite product of groups $H_i$. The
image of $U$ lies in the product of $N_i$ and contains the individual
axes. On those axes the character $\chi$ restricts to $\psi_i$. The
inclusions in both directions ensure that these data determine the
whole subgroup and character. At the distinguished position $r$, the
isomorphism $\beta$ identifies the subgroup and character with $(U_0,\chi_0)$
on a residual group $R$ in the same way.

For each $a$, write $\pi_a$ in the $\alpha$ coordinates as an external
product. Assume all nonresidual factors have Whittaker dimension one and
the residual factor corresponds to $\sigma_a$ by $\beta$. Then

$$
\operatorname{Hom}_U(\pi_a,\chi)\simeq
\operatorname{Hom}_{U_0}(\sigma_a,\chi_0)
$$

as complex vector spaces. No finite dimension assumption on the residual
space is needed. Given nonzero functionals on the other factors, choose
vectors on which their values are one. Evaluation at those vectors leaves
a functional on the residual factor. The inverse uses the product of
functionals. For a pure tensor, the one-dimensional condition makes each
slice in a nonresidual variable proportional to the chosen functional,
which explains the inverse identity.

Consequently `Generic.SmoothStrong` for the residual family gives the
same property for $\pi_a$ with any pullback of the residual labels. In an
application to a Levi packet one must identify its classes and labels with
this family and pullback, and check the subgroup inclusions. No conclusion
about the number of extensions to a disconnected group is asserted.
