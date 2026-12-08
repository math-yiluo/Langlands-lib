# Positive weights from a point of a local field moved into the maximal ideal

## Statement

`HomScheme.baseChange_map_left_fst`: for a homomorphism \(\varphi\colon H\to H'\) of
group schemes over \(S\) and a base change \(b\colon S'\to S\), the base-changed
map \(\varphi_{S'}\) followed by the projection \(H'_{S'}\to H'\) equals the
projection \(H_{S'}\to H\) followed by \(\varphi\) (on underlying schemes).

`exists_weight_bound_of_localField`: let \(L\) be a field, \(G\) a connected
reductive group over \(L\), \(i\colon T\to G\) a maximal torus with \(T\) split
(and \(T\to\operatorname{Spec}L\) affine), and \(\rho\colon G\to\mathrm{GL}_n\)
a matrix representation. Let \(b=(b_c)\) be a basis of \(L^n\) with
\(b_c\) in the character space of \(\rho\circ i\) for the character
\(\theta_c\), and let \(B\) be the matrix of coordinates in this basis
(`basisCoordinateGL b`). Let \(F\) be a nonarchimedean local field with ring
of integers \(\mathcal O_F\), an \(L\)-algebra, maximal ideal
\(\mathfrak m\) and residue field \(\kappa\). Let \(w\in L^n\) and let
\(x\colon\operatorname{Spec}F\to G\) be a point lying over
\(\operatorname{Spec}F\to\operatorname{Spec}\mathcal O_F\to\operatorname{Spec}L\)
such that every coordinate of \(\rho(x)\,w\) (`specMatrix`) lies in the image of
\(\mathfrak m\). Then there are a cocharacter \(\nu\) of \(T\) and a point
\(y\colon\operatorname{Spec}\kappa\to G\) lying over
\(\operatorname{Spec}\kappa\to\operatorname{Spec}\mathcal O_F\to\operatorname{Spec}L\)
such that, for every \(c\),
\[
\bigl(\bar B\,\rho(y)\,\bar w\bigr)_c\neq 0\implies
\langle\theta_c,\nu\rangle\ge 1,
\]
where bars denote reduction \(L\to\mathcal O_F\to\kappa\) and
\(\langle\ ,\ \rangle\) is `latticePairing` after
`rationalCharacters.equivCharacterLattice`.

In words: if \(\rho(x)w\) reduces to zero, then after moving \(w\) by a point
\(y\) of \(G\) over the residue field, every basis coordinate of \(\rho(y)w\)
that survives has positive weight for one cocharacter \(\nu\). This is the
local-field step of the classical proof of the Hilbert–Mumford criterion,
which decomposes a point of \(G\) over a field of Laurent series by the
Iwahori/Cartan decomposition (Mumford–Fogarty–Kirwan, *Geometric Invariant
Theory*, Chapter 2, §1); here the field is a nonarchimedean local field
\(F\) and the decomposition is the Cartan decomposition of the hyperspecial
subgroup \(G(\mathcal O_F)\).

## Proof

Write \(G_{\mathcal O}\) and \(G_F\) for the base changes of \(G\) to
\(\mathcal O_F\) and then to \(F\), and \(\rho_{\mathcal O}\), \(\rho_F\) for
the representations. The point \(x\) gives a rational point \(g\in G_F(F)\)
with \(\rho_F(g)=\rho(x)\) (`specMatrix_baseChange`,
`rationalMatrix_eq_specMatrix`).

1. **Cartan decomposition.** `exists_cartan_baseChange` writes
   \(g=y_1\,i_F(s)\,y_2\) with \(y_1,y_2\in G_{\mathcal O}(\mathcal O_F)\) and
   \(s\in T_F(F)\). By `rationalMatrix_baseChangeSectionHom` the integral
   factors have matrices \(P_1'=\rho_{\mathcal O}(y_1)\) and
   \(P_2=\rho_{\mathcal O}(y_2)\) over \(\mathcal O_F\); the torus factor has
   matrix \(D=\rho(i\circ\sigma)\), where \(\sigma\colon\operatorname{Spec}F\to T\)
   is \(s\) followed by the projections (`HomScheme.baseChange_map_left_fst`).
2. **Diagonalising the torus factor.** The columns of \(B^{-1}\) are the
   basis vectors \(b_c\), so by the eigen-equation
   `specMatrix_mulVec_of_mem_characterSpace`,
   \(D=B^{-1}\operatorname{diag}(d)\,B\) with \(d_c=\theta_c(\sigma)\in F^\times\).
3. **Integral coordinates.** Put \(P_1=P_1'B^{-1}\in\mathrm{GL}_n(\mathcal O_F)\)
   and \(u=B\,P_2\,w\in\mathcal O_F^n\). Then
   \(\rho(x)w=P_1\operatorname{diag}(d)\,u\), so every coordinate of
   \(P_1\operatorname{diag}(d)\,u\) lies in \(\mathfrak m\).
4. **Units force divisibility.** The residue of \(u_c\) is the \(c\)-th
   coordinate of \(\bar B\,\rho(y)\,\bar w\) for
   \(y=\operatorname{Spec}\kappa\to\operatorname{Spec}\mathcal O_F\xrightarrow{y_2}G_{\mathcal O}\to G\)
   (`specMatrix_comp`, `specMatrix_baseChange`). If it is nonzero, \(u_c\) is
   a unit, and `exists_mem_ideal_of_mulVec_diagonal` (multiply by
   \(P_1^{-1}\)) gives \(d_c\in\mathfrak m\).
5. **The cocharacter.** `IsSplitTorus.exists_cocharacter_pairing_characterEval`,
   applied to \(\sigma\) and the normalised valuation `localFieldOrder F`,
   gives \(\nu\) with \(\langle\theta_c,\nu\rangle=\operatorname{ord}_F(d_c)\)
   for all \(c\); and `one_le_localFieldOrder` turns \(d_c\in\mathfrak m\) into
   \(\operatorname{ord}_F(d_c)\ge 1\).
