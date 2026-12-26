# Integral cocharacters of the geometric quotient

`diagramGeometricQuotient` proves
[`DiagramGeometricQuotientStatement`](DiagramGeometricQuotient.md).
This is the quotient step of the chain of tori in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.3, p. 151.

## Reduction to split tori

The field \(K\) is algebraically closed of characteristic zero, hence a
separable closure of \(F\), so the base changes \(A=T_K\) and \(C=U_K\)
are split tori (`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`).
The equivalences `baseChangeCoeffEquiv` identify the \(K\)-points of \(T\)
and \(U\) with the rational points of \(A\) and \(C\), compatibly with
\(q\) and with \(\alpha\) (`baseChangeCoeffEquiv_map`). Under them the
hypothesis `IsDiagramQuotient` says that \(q\) is onto on rational points
with kernel \(\{y\,a(y)^{-1}\}\), where \(a=\alpha_K\). The morphisms
\(v_i=(\alpha^i)_K\) satisfy \(v_0=1\), \(a v_i=v_i a=v_{i+1}\) and,
since \(\alpha^n=1\), \(v_n=1\). The rest of the proof, the private
theorem `exact_split`, works with split tori over an algebraically closed
field of characteristic zero.

## Split tori

Write morphisms of commutative group schemes additively and put
\(d=1-a\). Evaluation of \(d\) at a point \(t\) is \(t\,a(t)^{-1}\).
Two morphisms out of a split torus that agree on rational points are
equal (`IsSplitTorus.hom_ext_kpoints`); this density argument gives
\(q\circ d=0\).

**Surjectivity.** The lemma `surjective_of_surjective_rationalPoints` in
`Langlands.Geometry.Building.TorusFiltration.ZeroPlusProof`
shows that a homomorphism of affine group schemes of finite type over an
algebraically closed field which is onto on rational points is surjective:
its image is constructible, and a nonempty constructible complement would
contain a closed point
(`GroupScheme.CentralizerProduct.constructible_nonempty_inter_closedPoints`),
which is a rational point outside the image. Applied to \(q\) it makes
\(q\) surjective, hence an epimorphism of tori
(`IsTorus.epi_of_surjective_hom`). The scheme kernel of \(q\) is affine of
finite type, hence smooth by Cartier's theorem in characteristic zero
(`affineCartierSmooth`). The lift \(A\to\ker q\) of \(d\)
(`CommGroupScheme.kernelLift`) is onto on rational points by the kernel
hypothesis, so it is surjective by the same lemma and \(\ker q\) is
connected as the image of the connected torus \(A\).
`IsSplitTorus.cocharacter_surjective_of_smooth_connected_kernel` now lifts
every integral cocharacter of \(C\) through \(q\).

**Kernel.** The private theorem `decomposition` constructs morphisms
\(N_i,c_i\colon A\to A\) starting at \(N_0=c_0=0\) and replacing them by
\(N_i+v_i\), \(c_i+N_i\) at each step. Induction gives
\[
  N_i d=dN_i=1-v_i,\qquad N_i+d c_i=i\,\mathrm{id}.
\]
Let \(x\) be a cocharacter with \(q\circ x=0\). Every rational point of
\(x\) lies in the kernel of \(q\), hence in the image of \(d\). As
\(v_n=1\), the first identity gives \(N_n d=0\), so \(N_n\circ x\)
vanishes on the rational points of \(\mathbb G_m\) and hence vanishes
(the private theorem `period`). The second identity then gives
\(nx=d\circ c_n\circ x=y-a\circ y\) with \(y=c_n\circ x\). Conversely if
\(mx=y-a\circ y\) for some \(m>0\), then \(m(q\circ x)=q\circ d\circ y=0\),
and \(q\circ x=0\) because the cocharacter lattice of the split torus
\(C\) is torsion-free (`IsSplitTorus.torsionFree_cocharacterLattice`).
This proves both descriptions of the kernel of \(\pi\).
