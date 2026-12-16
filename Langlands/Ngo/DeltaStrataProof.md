# Geometric lifts compute the defect of a scheme point (proof)

This module proves `Langlands.Ngo.DeltaGeometricPointStatement` from
`Langlands.Ngo.DeltaStrata` as the theorem `Langlands.Ngo.deltaGeometricPoint`.
Throughout, $A$ is a scheme, $D$ is a `GeometricDeltaFunction A`, and $D$
satisfies `DeltaExtensionInvariant A D`: $D(L, a\circ e) = D(K, a)$ for every
geometric point $a:\operatorname{Spec}K\to A$ and every morphism
$e:\operatorname{Spec}L\to\operatorname{Spec}K$ with $K$ and $L$ algebraically
closed. The argument is the one indicated in the Markdown of
`Langlands.Ngo.DeltaStrata`: a geometric lift factors through the chosen
algebraic closure of the residue field.

## Auxiliary results

* `componentCountGeometricPoint_closedPoint`: the canonical geometric point
  `componentCountGeometricPoint x`, which is
  $\operatorname{Spec}\overline{\kappa(x)}\to\operatorname{Spec}\kappa(x)\to A$,
  sends the closed point of $\operatorname{Spec}\overline{\kappa(x)}$ to $x$.
  This is Mathlib's `Scheme.fromSpecResidueField_apply`.

* `exists_comp_componentCountGeometricPoint`: for $K$ algebraically closed and
  $a:\operatorname{Spec}K\to A$ with $x = a(\text{closed point})$, there is a
  morphism $e:\operatorname{Spec}K\to\operatorname{Spec}\overline{\kappa(x)}$
  with $e$ followed by `componentCountGeometricPoint x` equal to $a$. Proof:
  Mathlib's `Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField`
  factors $a$ as $\operatorname{Spec}\varphi$ followed by
  `A.fromSpecResidueField x` for a ring map $\varphi:\kappa(x)\to K$. Making $K$
  a $\kappa(x)$-algebra through $\varphi$, `IsAlgClosed.lift` gives a
  $\kappa(x)$-algebra map $\psi:\overline{\kappa(x)}\to K$, where
  $\overline{\kappa(x)}$ is `AlgebraicClosure (A.residueField x)`. Since $\psi$
  restricts to $\varphi$ on $\kappa(x)$, the composite
  $\kappa(x)\to\overline{\kappa(x)}\xrightarrow{\psi}K$ is $\varphi$, and
  $e=\operatorname{Spec}\psi$ works by functoriality of $\operatorname{Spec}$.

* `deltaAtPoint_closedPoint`: under extension invariance, for every geometric
  point $a:\operatorname{Spec}K\to A$,
  `deltaAtPoint A D (a (closedPoint K)) = D K a`. Proof: `deltaAtPoint A D x`
  is by definition $D(\overline{\kappa(x)}, \texttt{componentCountGeometricPoint } x)$;
  extension invariance applied to the factorization above turns it into
  $D(K, \texttt{componentCountGeometricPoint } x\circ e) = D(K,a)$.

## The three parts of the statement

Write $\delta$ for `deltaAtPoint A D`.

1. *Level sets.* If $\delta(x)=d$, the canonical geometric point over $x$,
   with $K=\overline{\kappa(x)}$, is a lift with value $d$, by
   `componentCountGeometricPoint_closedPoint` and the definition of $\delta$.
   Conversely, a lift $a$ of $x$ with $D(K,a)=d$ gives $\delta(x)=D(K,a)=d$ by
   `deltaAtPoint_closedPoint`.
2. *Every lift computes $\delta$.* This is `deltaAtPoint_closedPoint`.
3. *Pullbacks.* For $p:P\to A$ and $b:\operatorname{Spec}K\to P$, the image of
   the closed point under $b$ lies in `pointedAnisotropicDeltaStratum p δ d`
   exactly when $\delta(p(b(\text{closed point})))=d$. The point
   $p(b(\text{closed point}))$ is the image of the closed point under
   $p\circ b$ (written `b ≫ p` in Lean), so `deltaAtPoint_closedPoint` for
   `b ≫ p` rewrites this condition to $D(K, p\circ b)=d$. No property of $p$ is
   used.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
