# Lifts of neutral centralizer points fix the upstairs point

This module proves the `fixes` field of `Auxiliary.Projection`. The only extra input is
a linear-algebra hypothesis on the differential of the twisted adjoint action. Composition
is written as for functions: $g \circ f$ is `f ≫ g`.

## Setting

$F$ is a field of characteristic zero and `E : Auxiliary θ φ` is an auxiliary datum: a
central extension $1 \to C \xrightarrow{E.i} J \xrightarrow{\pi} H \to 1$ of connected
reductive groups (taken from `E.upstairs` and `E.downstairs`) by an induced torus $C$, with
$\pi \circ \varphi = \theta \circ \pi$. For a rational point $P$ of $J$, write
$\sigma = \operatorname{Ad}_\varphi(P)$ (`adjointAt φ P`) and
$\tau = \operatorname{Ad}_\theta(\pi(P))$. Write $D = 1 - d\sigma$ on the Lie algebra
$\operatorname{Lie}(J)(F)$, where $d\sigma$ is `adjointDifferential φ P`.

## Results

- `targetMapLinear_comp_apply`: the differential of a composite is the composite of the
  differentials.
- `exists_epi_lift_of_surjective`: let $f : A \to B$ be a homomorphism over a field whose
  underlying morphism of schemes is surjective, and let $z$ be a rational point of $B$.
  Then there are a test object $T$, an epimorphism $q : T \to \operatorname{Spec} F$ and a
  $T$-point $w$ of $A$ with $f \circ w = z \circ q$. Take
  $T = \operatorname{Spec} F \times_B A$. Its first projection is surjective because $f$
  is, and it is an epimorphism because $\operatorname{Spec} F$ is reduced
  (`SurjectiveReducedEpi.over_epi_of_surjective`).
- `Auxiliary.fixes_of_semisimple`: suppose $D(DX) = 0$ implies $DX = 0$ for every
  $X \in \operatorname{Lie}(J)(F)$. Let $i : Z \to H$ be a smooth affine closed subgroup
  representing the fixed subgroup of $\tau$. Then for every rational point $x$ of $J$ with
  $\pi(x)$ in the image of the rational points of the identity component $Z^\circ$
  (`neutralPoints i`), the twisted conjugate of $P$ by $x$ is $P$.

## Proof of `Auxiliary.fixes_of_semisimple`

1. *A model upstairs.* `exists_smooth_fixedModel` gives a smooth affine closed subgroup
   $i_J : Z_J \to J$ representing the fixed subgroup of $\sigma$, so
   $\sigma \circ i_J = i_J$. By `Auxiliary.adjointAt_hom_comp_π`, $\pi \circ i_J$ lands in
   the fixed subgroup of $\tau$. So it factors as $i \circ \rho$ for some
   $\rho : Z_J \to Z$ (`SubgroupFunctor.IsRepresentedBy.liftOfLE`). Let
   $\rho^\circ : Z_J^\circ \to Z^\circ$ be its restriction to identity components
   (`IdentityComponent.map`).
2. *$\pi$ is smooth.* Its kernel is the torus $C$, which is smooth
   (`IsFppfQuotient.smooth_of_smooth_kernel`).
3. *$d\rho^\circ$ is surjective.* Let $\bar Y \in \operatorname{Lie}(Z^\circ)$ have image
   $Y$ in $\operatorname{Lie}(H)$. By the fixed tangent theorem `fixedTangent`, $Y$ is
   fixed by $d\tau$. Since $\pi$ is smooth, $d\pi$ is surjective
   (`Lie.targetMapLinear_surjective_of_smooth`), so $Y = d\pi(X)$ for some $X$. Because
   $d\pi \circ d\sigma = d\tau \circ d\pi$, we get $d\pi(DX) = 0$. The kernel of $d\pi$ is
   the Lie algebra of $C$ (`lie_range_kernelι_eq_ker_targetMapLinear`, the kernel clause of
   `E.quotient`, `SubgroupFunctor.lie_eq_range`). So $DX = d(E.i)(c)$ for some $c$, and
   $D(DX) = 0$ because $\sigma \circ E.i = E.i$ (`Auxiliary.i_comp_adjointAt_hom`). The
   hypothesis gives $DX = 0$. By `fixedTangent` for $J$, $X$ is the image of some
   $\bar X \in \operatorname{Lie}(Z_J^\circ)$. Injectivity of the differential of the
   closed immersion $Z^\circ \to H$ then gives $d\rho^\circ(\bar X) = \bar Y$.
4. *$\rho^\circ$ is surjective.* Both identity components are smooth, connected and
   affine. A homomorphism between such groups with surjective differential is smooth and
   surjective (`Lie.smoothSurjectiveOfSurjectiveDifferential`).
5. *Conclusion.* Let $\pi(x)$ be the image of $z_0 \in Z^\circ(F)$. By
   `exists_epi_lift_of_surjective` there are an epimorphism $q : T \to \operatorname{Spec} F$
   and $w \in Z_J^\circ(T)$ with $\rho^\circ(w) = z_0 \circ q$. Let $w' \in J(T)$ be the image
   of $w$. Then $\pi(x \circ q) = \pi(w')$, so the fibre description of the fppf quotient
   (`IsFppfQuotient.fibers_iff`) gives $w' = (x \circ q)\cdot E.i(c)$ for some
   $c \in C(T)$. The automorphism $\sigma$ fixes $w'$, which lies in $Z_J$, and it fixes
   $E.i(c)$. Hence $\sigma$ fixes $x \circ q$, and cancelling the epimorphism $q$ gives
   $\sigma(x) = x$. So $x$ lies in the image of the rational points of $Z_J$. By the first
   clause of `schemeCentralizer`, that image is the twisted centralizer of $P$.
