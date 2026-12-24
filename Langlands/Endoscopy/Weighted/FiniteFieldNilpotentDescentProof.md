# Proof of finite-field descent of contraction for Lie vectors

The theorem `Facet.finiteFieldNilpotentDescent` proves
`FiniteFieldNilpotentDescentStatement` (in the module
`Langlands.Endoscopy.Weighted.FacetNilpotentLeading`). The setting is a
connected reductive group $G$ over a finite field $k$, an isomorphism
$\psi\colon G_{\bar k}\xrightarrow{\sim} H$ of the base change of $G$ to
$\bar k=$ `AlgebraicClosure k` onto a group $H$ over $\bar k$, and a rational
Lie vector $X\in\operatorname{Lie}G(k)$. Suppose some cocharacter $\nu$ of $H$
has the image of $X$ under the Lie map of $\psi$ in its strictly positive
weight span `Geometry.Building.cocharacterPositiveLie ν`. Then some
cocharacter $\chi$ of $G$ defined over $k$ has $X$ in its strictly positive
weight span.

Mathematically this is the rationality of optimal destabilizing
cocharacters over perfect fields (G. Kempf, *Instability in invariant
theory*, Ann. of Math. 108 (1978), §4), applied to the adjoint
representation. The Library proves that descent for matrix representations as
`MatrixRepresentation.hasRationalLaurentContraction_of_geometricContraction`,
in the module
`Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.RationalContraction`,
over every perfect field $k$. The proof here translates between weight spans of
Lie vectors and Laurent orbit coefficients of their coordinate vectors, and
applies that theorem.

## Steps of the Lean proof

Fix finite Lie coordinates `c : Lie.FiniteCoordinates G d`: a natural linear
isomorphism `c.equiv A` between the Lie algebra of $G$ over each
$k$-algebra $A$ and $A^d$. The proof uses `Lie.finiteCoordinates G`, which
exists because a connected reductive group is smooth, hence locally of finite
type. Let $\rho$ be the matrix representation `Lie.adjointRepresentation c`,
the adjoint representation read in these coordinates.

1. **Weight vectors under the Laurent point**
   (`characterValue_powerHom_laurentGmPoint`, `adjoint_laurent_of_mem`).
   Over a field $F$, the power character $t\mapsto t^n$ takes the value $T^n$
   at the universal point `Dynamic.CocharacterWeights.laurentGmPoint` of
   $\mathbb G_m$ over $F[T,T^{-1}]$. So if $Y$ lies in the weight space of a
   cocharacter $\chi$ for $t\mapsto t^n$, then
   $\operatorname{Ad}(\chi(T))\,Y=T^n\,Y$ over $F[T,T^{-1}]$.

2. **Orbit coefficients are coordinates of weight components**
   (`coeff_T_mul_C`, `equiv_smul_apply`, `equiv_laurent_base`,
   `cocharacterOrbitVector_adjoint`, `coeff_adjoint_laurent`). By naturality
   of `c`, the coordinates of a base-field vector extended to
   $F[T,T^{-1}]$ are constant Laurent polynomials. The Laurent orbit vector
   `cocharacterOrbitVector` of $\rho$ at the coordinates of $X$ is
   `c.equiv` applied to $\operatorname{Ad}(\chi(T))X$
   (`Lie.adjointRepresentation_affineAction`). Write $X$ as a sum of weight
   vectors (`Lie.iSup_weightSpace_powerHom_eq_top`) and apply step 1 to each
   one. This shows that the coefficient of $T^m$ in coordinate $j$ of the orbit
   vector is coordinate $j$ of the weight-$m$ component
   `DynamicLie.weightCoeffs F G χ X (fun _ => m)`. The proof is an induction
   over the supremum of weight spaces (`Submodule.iSup_induction`), with
   explicit linearity in the zero and sum cases.

3. **From coefficients back to weights**
   (`mem_cocharacterPositiveLie_of_coeff`). If every coefficient of
   nonpositive degree of the orbit vector vanishes, then by step 2 and the
   injectivity of `c.equiv`, every weight component of $X$ of nonpositive
   weight vanishes. So $X$ lies in the span of the weight spaces of weights
   $n+1$, $n\in\mathbb N$ (`cocharacterPositiveLie_eq_iSup_succ`,
   `DynamicLie.mem_iSup_weightSpace_iff`).

4. **The geometric seed** (`orbitOrderAtLeast_one_of_extension`). Let $K$ be
   a field extension of $k$ and $\chi$ a cocharacter of the base change
   $G_K$. Suppose the extension of $X$ to $K$, carried to the Lie algebra of
   $G_K$ by `Lie.kernelBaseChangeLinearEquiv`, lies in the strictly positive
   weight span of $\chi$. Then the orbit of the coordinate vector of $X$ under
   $\chi$ in the base-changed representation $\rho_K$ has order at least
   one (`CocharacterOrbitOrderAtLeast … 1`). Through the universal value
   `MatrixRepresentation.cocharacterOrbitVector_eq_universalValue`, the orbit
   vector is the coordinate vector of $\operatorname{Ad}(\chi(T))$ applied to
   that extension (`Lie.kernelBaseChangeLinearEquiv_naturality`,
   `Lie.kernelBaseChangeLinearEquiv_adjoint`). Step 1 for the weights $n+1$
   then shows that no coefficient of degree below one survives. The two
   private auxiliary lemmas `laurentGmPoint_eq_universalPoint` and
   `affineBaseChangeEquiv_laurentGmPoint` identify the Laurent point over $K$
   with the universal point used by `universalValue`. They restate private
   lemmas of the module
   `Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.LaurentBaseChange`.

5. **Transport along $\psi$** (`targetMapLinear_inv_hom`,
   `mem_cocharacterPositiveLie_of_iso`). The Lie map of $\psi^{-1}$ sends each
   weight space of $\nu$ into the corresponding weight space of
   $\nu\circ\psi^{-1}$ (`lieKernelHomLinear_mem_weightSpace`). The Lie maps of
   $\psi$ and $\psi^{-1}$ are mutually inverse. So if the image of $Y$ under
   the Lie map of $\psi$ is in the strictly positive weight span of $\nu$,
   then $Y$ is in that of the cocharacter $\nu\circ\psi^{-1}$ of $G_{\bar k}$.

6. **Conclusion** (`finiteFieldNilpotentDescent`). By step 5 the extension
   of $X$ lies in the strictly positive weight span of $\nu\circ\psi^{-1}$.
   Step 4 with $K=\bar k$ then gives the seed of
   `MatrixRepresentation.hasRationalLaurentContraction_of_geometricContraction`
   for $\rho$ and the coordinates of $X$; a finite field is perfect. That
   theorem gives a cocharacter $\chi$ of $G$ over $k$ whose Laurent orbit
   of the coordinate vector of $X$ has no coefficient of nonpositive degree.
   Step 3 places $X$ in the strictly positive weight span of $\chi$.

The file declares a local instance `nilpotentDescentAffineBaseChange`: the
base change of an affine group scheme along a field extension is affine.
