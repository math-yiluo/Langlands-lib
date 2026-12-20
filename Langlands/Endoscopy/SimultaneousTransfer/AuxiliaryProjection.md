# Neutral centralizers and the projection of an auxiliary lift

`auxiliaryProjection` proves `AuxiliaryProjectionStatement` from
[`Auxiliary.lean`](Auxiliary.md), whose page explains the statement and its source in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*.

Let $F$ be a field of characteristic zero and `E : Auxiliary θ φ` an auxiliary datum: a
central extension $1 \to C \to J \xrightarrow{\pi} H \to 1$ of quasi-split connected
reductive groups by an induced torus, where the automorphisms $\varphi$ of $J$ and
$\theta$ of $H$ are geometrically inner and compatible with $\pi$. Let $p$ be a strongly
regular point upstairs (`Regular φ`). The theorem produces an `E.Projection p`:

- a `SemisimpleModel` of the projected point $\pi(p)$. This consists of a proof that
  $\pi(p)$ is twisted semisimple, and a smooth affine group $Z$ with a homomorphism
  $i : Z \to H$ representing the fixed subgroup of $\operatorname{Ad}_\theta(\pi(p))$;
- `le`: the rational points of the identity component $Z^\circ$ centralize $\pi(p)$;
- `fixes`: every rational point $x$ of $J$ with $\pi(x)$ in the image of $Z^\circ(F)$
  fixes $p$ under twisted conjugation: `(rationalTwist φ).conj x p = p`.

## Proof

The proof uses the following Library results and the helper modules
[`AuxiliaryProjectionBasic`](AuxiliaryProjectionBasic.md),
[`AuxiliaryProjectionSemisimple`](AuxiliaryProjectionSemisimple.md),
[`AuxiliaryProjectionTorus`](AuxiliaryProjectionTorus.md),
[`AuxiliaryProjectionDifferential`](AuxiliaryProjectionDifferential.md) and
[`AuxiliaryProjectionFixes`](AuxiliaryProjectionFixes.md).

1. *The model.* $H$ is connected reductive, hence smooth and affine. By
   `exists_smooth_fixedModel`, the fixed subgroup of $\operatorname{Ad}_\theta(\pi(p))$ is
   represented by a smooth affine closed subgroup $i : Z \to H$.
2. *Semisimplicity downstairs.* The point $p$ is twisted semisimple, since its regular
   model contains a semisimple model. `twistedSemisimple_project` transports this to
   $\pi(p)$.
3. *`le`.* This is the second clause of `schemeCentralizer` for $H$, $\theta$, $\pi(p)$
   and $i$.
4. *`fixes`.* `Auxiliary.fixes_of_semisimple` reduces this to a statement about the
   differential: $1 - d\operatorname{Ad}_\varphi(p)$ has no nontrivial Jordan block for the
   eigenvalue zero. `sub_adjointDifferential_of_twistedSemisimple` proves this statement
   as follows.
   - Since $\varphi$ is geometrically inner, over an algebraic closure $\bar F$ it is
     $\operatorname{int}(t)$. By `baseChange_innerIso_hom` and `innerIso_mul_hom`, the
     base change of $\operatorname{Ad}_\varphi(p)$ is conjugation by $s = p_{\bar F}\,t$.
   - Twisted semisimplicity of $p$ gives a Borel pair $T \subset B$ of $J_{\bar F}$
     preserved by conjugation by $s$. By `mem_torus_of_preserves_borelPair`, $s = j(t_0)$
     for a point $t_0$ of the maximal torus $j : T \to J_{\bar F}$.
   - `sub_adjointDifferential_of_torusPoint` then gives the statement: $t_0$ acts on each
     weight space of the split torus $T$ by a scalar, and the property descends from
     $\bar F$ to $F$.
