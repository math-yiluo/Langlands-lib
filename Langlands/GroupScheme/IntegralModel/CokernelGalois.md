# Coefficient compatibility of integral quotients from a descended cokernel

## The compatibility

Let \(\Gamma\) index maps on a commutative group \(G\) and a module
\(V\). For subgroups \(I,J\) of \(G\) and submodules \(C,D\) of \(V\),
`PointLieQuotientGalois` asserts that there is a group isomorphism
\[
e:I/(I\cap J)\;\cong\;C/(C\cap D)
\]
such that, whenever \(e\) sends the class of \(g\in I\) to the class of
\(X\in C\) and \(\sigma\in\Gamma\), then \(\sigma g\in I\),
\(\sigma X\in C\), and \(e\) sends the class of \(\sigma g\) to the
class of \(\sigma X\). `PointLieQuotientGalois.exists_equiv` unfolds the
definition, and `PointLieQuotientGalois.congr` transports it along
equalities of the four subobjects.

## The theorem

Let \(R\) be a local domain with fraction field \(K\) and perfect
residue field \(k\) of prime characteristic \(p\). Let \(A\) be a
Henselian local domain with fraction field \(L\), local over \(R\), with
algebraically closed residue field \(\kappa\). Let \(G\) be an affine
\(K\)-group with \(G_L\) commutative for a field extension \(K\to L\)
compatible with the maps from \(R\) and \(A\). Let \(M,N\) be integral
models of \(G\) over \(R\), with extensions \(M_A,N_A\) to \(A\).
`DescendedCokernelPointLieGaloisStatement` uses the following hypotheses.

- \(M_A\) and \(N_A\) are smooth, and \(f:N_A\to M_A\) is a homomorphism
  over the identity of \(G_L\).
- The first congruence subgroup of \(M_A\) lies in \(N_A(A)\), and
  \(\mathfrak m_A\operatorname{Lie}M_A\subset\operatorname{Lie}N_A\).
- \(g^p\in N_A(A)\) for every \(g\in M_A(A)\).
- Each \(\sigma\in\operatorname{Aut}(L/K)\) has a given restriction
  \(\alpha(\sigma)\in\operatorname{Aut}(A/R)\) compatible with \(A\to L\).
- \(Q_0\) is a smooth, connected, commutative, affine \(k\)-group and
  \(q_0:\overline M\to Q_0\) a homomorphism from the special fibre of
  \(M\), such that the composite \(q'\) of the canonical isomorphism
  \(\overline{M_A}\cong\overline M_\kappa\) with \((q_0)_\kappa\) is
  surjective on \(\kappa\)-points and on Lie algebras, with kernels the
  images of \(\bar f\).

The conclusion is `PointLieQuotientGalois` for the action of
\(\operatorname{Aut}(L/K)\) on \(G(L)\) by `rationalConjugate`, its
action on the generic Lie algebra of \(G_L\) by
`modelGenericLieConjugate` (the map `Lie.baseChangeGaloisEquiv` read
through `GenericLie.equiv`), the subgroups \(N_A(A)\) and \(M_A(A)\), and
the Lie lattices of \(N_A\) and \(M_A\).

## Proof

`pointLieQuotientGalois_of_descendedCokernel` composes the point
comparison \(e_P\), the point-to-Lie isomorphism \(v\), and the inverse
of the Lie comparison \(e_L\).
\[
M_A(A)/N_A(A)\;\xrightarrow{e_P}\;Q_0(\kappa)\;\xrightarrow{v}\;
\operatorname{Lie}(Q_0)_\kappa\;\xleftarrow{e_L}\;
\operatorname{Lie}M_A/\operatorname{Lie}N_A .
\]

`pointQuotientEquivSpecialFibreCokernel` gives \(e_P\) from the
congruence inclusion and exactness of \(q'\) on points. It sends the
class of an integral section \(x\) to \(q'\) of its reduction, which
equals \((q_0)_\kappa\) applied to `residueBaseChangePoint` of \(x\).
`lieLatticeQuotientEquivCokernelLie` gives \(e_L\) from the lattice
inclusion and exactness of \(q'\) on Lie algebras. It sends the class of
an integral Lie vector \(Y\) to the differential of \((q_0)_\kappa\)
applied to `residueBaseChangeLie` of \(Y\). Here `residueBaseChangeLie`
is compared with the reduction of \(Y\) pushed along the special-fibre
isomorphism by a chain of projection lemmas, each closed by reflexivity
or extensionality.

Because \(e_P\) is an isomorphism and \(p\)th powers of \(M_A(A)\) lie
in \(N_A(A)\), every element of \(Q_0(\kappa)\) is killed by \(p\).
`RelativeRoot.exists_galoisEquivariantPointLieEquiv_of_residuePower`
uses vector group coordinates over \(k\) to give an isomorphism \(v\)
between \(Q_0(\kappa)\) and the Lie algebra of \((Q_0)_\kappa\) which
commutes with the coefficient actions of every
\(\beta\in\operatorname{Aut}(\kappa/k)\).

Equivariance is checked on representatives. An integral section \(x\)
and an integral Lie vector \(Y\) have coefficient conjugates
`coefficientConjugateSection` and `coefficientConjugateLie` under
\(\alpha(\sigma)\). Their images in \(G(L)\) and in the generic Lie
algebra are the conjugates under \(\sigma\) of the images of \(x\) and
\(Y\) (`integralPointMap_coefficientConjugateSection`,
`lieMap_coefficientConjugateLie`). So the two subobjects are stable.
On the residue side,
`residueQuotientPoint_coefficientConjugateSection` and
`residueQuotientLie_coefficientConjugateLie` show that \(e_P\) and
\(e_L\) intertwine these conjugations with the coefficient actions of
the residue automorphism \(\bar\alpha(\sigma)\) on \(Q_0(\kappa)\) and
on \(\operatorname{Lie}(Q_0)_\kappa\). The first follows from
`residueBaseChangePoint_coefficientConjugateSection` and naturality of
`rationalConjugate` for the \(k\)-homomorphism \(q_0\). The second
follows from `residueBaseChangeLie_coefficientConjugateLie` and
`Lie.baseChangeGaloisEquiv_target`. Since all three comparisons
intertwine the residue actions, the composite sends the class of the
conjugated section to the class of the conjugated Lie vector.

## Source

The proof adapts the special-fibre cokernel argument in Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition B.10.17,
printed p. 695. The quotient \(Q_0\) plays the role of
\(\overline{\mathscr T}_r/\operatorname{im}\overline{\mathscr T}_s\)
over the smaller residue field. The torus application uses integral
model descent from Remark B.10.15, added in the corrections of
1 November 2024, p. 50. The passage to vector group coordinates uses
Milne, *Algebraic Groups* (2017), Proposition 14.54, printed p. 297.
