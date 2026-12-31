# Successive local limits for orbital tensors

The application is to the ordinary character comparison in Arthur, *A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89. In (6.6) on p. 89 the compound form satisfies
\[
 I_M^{\mathcal E}(\phi',f)=
 \sum_{\pi\in\Pi(M_V^Z,\zeta_V)}\Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
The result here combines linear evaluations on orbital tensors from `SemiGlobal` with the one-coordinate integral limit of `SliceLimits`. The coefficients of the auxiliary finite row are arbitrary. Identifying a spectral transfer row and proving (6.6) are separate questions.

Write $e:W\simeq V$ for the identification of the tensor indices with the places of integration. Take a fixed algebraic tensor $q$ of local classes and a continuous compactly supported function $f$ on the product of the measured spaces of `SliceLimits`. For a finite row with coefficients $d_i$, `Matches` requires the following equality for **every** choice of indices $n:V\to\mathbb N$.
\[
 (\bigotimes_{w\in W}\ell_{w,n(e(w))})(q)
 = \sum_i d_i\int f(y)\prod_{v\in V}u_{i,v,n(v)}(y_v)\,dy.
\]
The probes on the left are local linear forms and the weights on the right are continuous. `compare` proves the same identity with forms $a_w$ and weights $b_{i,v}$ if the forms converge pointwise to $a_w$ and the moments of the weights on the slices of $f$ converge to those of $b_{i,v}$ with the uniform bound in `Approaches` for each $i,v$. No construction of matching probes is assumed to follow from convergence.

The proof inducts on the set of places where the limiting data have been substituted. For a new place, vary only its index. Convergence of tensor evaluation follows by induction on the tensor and continuity of finite products and sums. On the integral side `tendsto_update` applies to each entry of the finite row. Uniqueness of limits proves the identity after substitution at the new place. The argument uses independent indices throughout and requires no simultaneous limit theorem for the product of the varying weights.
