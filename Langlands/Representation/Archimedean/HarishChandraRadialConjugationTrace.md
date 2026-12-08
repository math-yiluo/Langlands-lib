# Twisted enveloping evaluation of conjugation-invariant germs

Let \(G\) be a finite-dimensional Hausdorff real Lie group with Lie algebra
\(\mathfrak g\). Inversion on smooth compactly supported tests transports the
left regular enveloping action to `rightRegularTestEnvelopingAction`. On a real
Lie generator \(X\) this action differentiates \(y\mapsto f(gy)\) at the identity
in direction \(X\). The action extends complex linearly. Each enveloping
operator preserves equality of germs by the local nature of the manifold
derivative and the generation of the enveloping algebra by its Lie elements.

`rightEnvelopingEvaluation a f` is the linear functional \(T_a\) that applies this
action to \(f\) and evaluates the resulting function at \(a\).
`HarishChandraRadialConjugationTraceStatement` gives
\[
T_a(\iota(Z)u)=T_a\bigl(u\iota(\operatorname{Ad}(a)Z)\bigr)
\]
for \(Z\in\mathfrak g_{\mathbb C}\) and \(u\in U(\mathfrak g_{\mathbb C})\)
when \(f\) takes equal values at conjugate points in a neighborhood of \(a\).

For a real direction \(X\), the right derivative at \(a\) equals the positive
left derivative in direction \(\operatorname{Ad}(a)X\) by the chain rule for
inner conjugation. The positive left derivative commutes with every right
enveloping operator. For single generators this is
`groupDirectionalValue_prod_commute` applied to the two variables of
\((y,z)\mapsto f(ygz)\). Commutation then extends to the generated algebra.
Near \(a\), positive left and right derivatives of \(f\) in the same direction
agree because \(yg\) and \(gy\) are conjugate and both lie in the neighborhood
for \(y\) near the identity. Germ preservation lets this equality be used
inside the right enveloping operator. Tensor product induction gives the
identity for complex directions. This supplies the twisted trace relation
used to reduce evaluation at a Cartan point to its fixed directions.
