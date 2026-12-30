# Stable pullback at an elliptic occurrence

`CoveringSpecializationStatement` gives the application of Proposition VII.4.6 in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.9, p. 832. Write $H=\bar H$ and $U=\bar H_{\rm SC}$. The modified Tamagawa numbers in that application are $\tau'(H)=\tau(H)$ and $\tau'(U)=\tau(U)=1$. The equality there is

$$
 \iota_{U,H}^* SA^U_{\rm unip}(V) = \tau(H)^{-1}SA^H_{\rm unip}(V).
$$

In the [product of local evaluations](DescentIndividual.md), this is the third condition in `Product.Laws`, written `B.D.comp B.pull = (↑(Y.o h).τ : ℂ)⁻¹ • (Y.o h).unipotent`. The comparison concerns an individual occurrence before summing over the relevant profiles.

## Two descriptions at the identity

The [stable covering calculation](CoveringStable.md) of VII.4.6, pp. 809–811, uses parameters on both sides. The [occurrence](DescentAssembly.md) downstairs also uses a parameter. Upstairs the first [nonstandard chart](NonstandardExponential.md) uses the tuple of local identity classes. To relate them we use the parameters of VII.1.1, pp. 749–750, restriction of VII.1.4, p. 757 and the regrouping of VII.1.12, pp. 772–774.

`AtIdentity` asks that the marked global identity have exactly the given tuple of local labels and that the torus map be injective at one place of $V$. The first assertion gives the singleton fibre $\{x\mid\operatorname{loc}(x)=\chi_V(O)\}=\{[m]\}$. This criterion uses that the whole Weyl group fixes the identity coordinate and that its central Weyl group is full. It does not require injectivity of localization on general parameters.

`Model` fixes the parameter systems, the markings at both ends and the identity point of the occurrence. It requires the [rational and endoscopic localization inputs](ParameterLocalization.md) upstairs and a member of a family satisfying all the geometric, analytic, measure and transfer inputs of `CoveringStable`, with the two scalars specialized as above. Their arithmetic values and the existence of this family are inputs. The theorem identifies the upstairs parameter value with `Ordinary.unipotent`.

## Measure convention

Write $c=\prod_{v\in V}dg_v(K_v)$ for the product of masses of the compact reference sets with nonempty interior. The reference measures give them mass one. The theorem asserts $c\ne 0$. For the ordinary test pullback $p$ in reference coordinates and the stable pullback $b$ in chart coordinates, `projects` requires

$$
 \operatorname{cl}_U(pf)=c\, b(\operatorname{cl}_H f).
$$

This is the explicit coordinate compatibility required here for the measures discussed on p. 832. The theorem does not construct compatible measures from the central Lie algebras. The hypothesis on `B.D` is the second condition in `Product.Laws`. On a raw test $\phi$ it says that `B.D` on the stable class of $\phi$ is $c$ times the ordinary coefficient `U.unipotent` on its invariant class. Thus the same $c$ occurs in the two comparisons. Neither a choice of unit masses for the actual chart measures nor an additional factor in the final pullback formula is required.
