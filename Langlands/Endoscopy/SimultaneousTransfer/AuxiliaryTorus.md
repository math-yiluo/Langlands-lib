# The projected neutral centralizer is a torus

`auxiliaryTorus` proves `AuxiliaryTorusStatement` from
[`AuxiliaryLevi.lean`](AuxiliaryLevi.md), whose page explains the statement and
its use in parabolic descent for auxiliary extensions (Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1).

## Statement

Let $F$ be a field of characteristic zero and `E : Auxiliary θ φ` an
[auxiliary datum](Auxiliary.md): a central extension
$1 \to C \to J \xrightarrow{\pi} H \to 1$ of quasi-split connected reductive
groups by a closed central induced torus $C$, with geometrically inner
automorphisms $\varphi$ of $J$ and $\theta$ of $H$ satisfying
$\pi \circ \varphi = \theta \circ \pi$. Let $p$ be a strongly regular point
upstairs (`Regular φ`) and `Q : E.Projection p`. Then the identity component
$Z^\circ$ of the smooth affine model $i : Z \to H$ of the fixed subgroup of
$\operatorname{Ad}_\theta(\pi(p))$ carried by `Q` is a torus. The full group $Z$
need not be commutative, and nothing is claimed about its other components.

Composition is written as for functions: $g \circ f$ is `f ≫ g`.

## Proof

Write $\sigma = \operatorname{Ad}_\varphi(p)$ (`adjointAt φ p`),
$\tau = \operatorname{Ad}_\theta(\pi(p))$ and $D = 1 - d\sigma$ on
$\operatorname{Lie}(J)(F)$.

1. *The model upstairs.* Since $p$ is regular, it has a `RegularModel`
   $R$: a smooth affine group $Z_J$ with $i_J : Z_J \to J$ representing the
   fixed subgroup of $\sigma$, such that $Z_J^\circ$ is a torus.
2. *No Jordan block.* The point $p$ is twisted semisimple (the field
   `semisimple` of $R$) and $\varphi$ is geometrically inner, so
   `sub_adjointDifferential_of_twistedSemisimple` shows that $D(DX) = 0$
   implies $DX = 0$ for every $X \in \operatorname{Lie}(J)(F)$.
3. *A smooth surjection of identity components.*
   `Auxiliary.exists_smooth_surjective_identityComponent` takes this
   hypothesis, the model $(Z_J, i_J)$ and the model $(Z, i)$ of `Q`, and
   produces a homomorphism $\rho^\circ : Z_J^\circ \to Z^\circ$ whose
   underlying morphism of schemes is smooth and surjective. Its proof is the
   first part of the argument of `Auxiliary.fixes_of_semisimple`:
   - Since $\pi \circ \sigma = \tau \circ \pi$ (`Auxiliary.adjointAt_hom_comp_π`)
     and $\sigma \circ i_J = i_J$, the composite $\pi \circ i_J$ lands in the
     fixed subgroup of $\tau$, so it factors as $i \circ \rho$ for some
     $\rho : Z_J \to Z$ (`SubgroupFunctor.IsRepresentedBy.liftOfLE`). Let
     $\rho^\circ$ be its restriction to identity components
     (`IdentityComponent.map`).
   - The projection $\pi$ is smooth, since its kernel is the torus $C$
     (`IsFppfQuotient.smooth_of_smooth_kernel`), so $d\pi$ is surjective
     (`Lie.targetMapLinear_surjective_of_smooth`).
   - Let $\bar Y \in \operatorname{Lie}(Z^\circ)$ have image $Y$ in
     $\operatorname{Lie}(H)$. By `fixedTangent`, $Y$ is fixed by $d\tau$.
     Write $Y = d\pi(X)$. Then $d\pi(DX) = 0$, so $DX$ lies in the Lie
     algebra of $C$ (`lie_range_kernelι_eq_ker_targetMapLinear`, the kernel
     clause of `E.quotient`, `SubgroupFunctor.lie_eq_range`). Since $\sigma$
     fixes $C$ pointwise (`Auxiliary.i_comp_adjointAt_hom`), $D(DX) = 0$, and
     step 2 gives $DX = 0$. By `fixedTangent` for $J$, $X$ is the image of
     some $\bar X \in \operatorname{Lie}(Z_J^\circ)$, and injectivity of the
     differential of the closed immersion $Z^\circ \to H$ gives
     $d\rho^\circ(\bar X) = \bar Y$. So $d\rho^\circ$ is surjective.
   - Both identity components are smooth, affine and connected, so
     `Lie.smoothSurjectiveOfSurjectiveDifferential` shows that $\rho^\circ$
     is smooth and surjective.
4. *Image of a torus.* A smooth morphism is flat and locally of finite
   presentation. By `IsTorus.of_fppfHom`, an affine group over a field that
   is the image of a torus under a flat, surjective homomorphism locally of
   finite presentation is a torus. Applied to $\rho^\circ$ and the torus
   $Z_J^\circ$, this shows that $Z^\circ$ is a torus.

Geometrically, step 3 says that the neutral centralizer downstairs is the
image of the neutral centralizer upstairs; the torus property then passes to
the image.
