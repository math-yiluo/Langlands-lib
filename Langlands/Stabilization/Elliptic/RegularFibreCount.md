# The size of an adelic fibre in an inner form

`RegularFibreCountStatement` gives (9.6.2) and (9.6.3) and the lemma of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), pp. 394–395, with the two tori in their respective groups.

Fix a reference class $z$ with torus $T_0$ in the quasi-split group $G_0$. Write

$$C_z=\operatorname{coker}\big[\ker^1(F,Z(\widehat G_0))\longrightarrow
\ker^1(F,\widehat T_0)\big].$$

Here `Cokernel` uses `centreToTorusSha` on continuous cohomology. The statement asserts finiteness of $C_z$ and $\mathfrak K(T_0/F)$ and the rational equality

$$\frac{|C_z|}{|\mathfrak K(T_0/F)|}
=\frac{\tau_1(G)}{\tau_1(T_0)}.$$

For an adelic class $a$ above $z$ with a rational representative in $G$ of centralizer $T$, `Fibre` consists of all rational conjugacy classes localizing to $a$. It is finite, is in bijection with $\ker[\ker^1(F,T)\to\ker^1(F,G)]$, and has cardinality $|C_z|$. There is no positive count asserted for a class without a rational lift.

The explicit input `TorusShaDualityStatement` is the functorial torus duality used in [RegularClassCount](RegularClassCount.md). The additional comparison here is between the count for the rational lift and the invariants of the reference class, using the isomorphism of centralizer tori and the common relative factor in [RegularInnerForm](RegularInnerForm.md).
