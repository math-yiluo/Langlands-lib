# Semisimplicity of the complexified Betti tower of the Harris CM Shimura varieties

This module states, without proving it, that the complexified Betti cohomology of the
tower of Harris CM Shimura varieties attached to a division algebra is a semisimple
representation of the finite-adelic group.

## The statement

The data are those of `HarrisCMMatsushimaBettiReduction`: a central simple unitary datum
`D` of rank \(r + 1\) over the CM field \(F\) with totally real subfield \(E\) and
algebra \(A\) (finite-dimensional over \(\mathbb Q\)), signature charts `C`, a number
field \(K\), a finite-dimensional \(K\)-vector space \(W\), and an algebraic
representation `ρ` on \(W\) of the unitary similitude group over \(K\). Here \(G\) is the
similitude group over \(\mathbb Q\) of the involution `D.rationalInvolution` of \(A\)
(the involution of `D` regarded as \(\mathbb Q\)-linear), and `ρ` is an
`AlgebraicRepresentation` of its base change
`D.rationalInvolution.baseChange K` to \(K\). Every central simple unitary datum has rank
greater than one (`CentralSimpleUnitaryData.rank_gt_one`), so writing the rank as
\(r + 1\) excludes no datum.

The instance arguments `[IsCMField F]`, `[IsScalarTower E F A]`, `[IsScalarTower ℚ F A]`
and `[Module.Finite K W]` are binders of the definition itself, so the proposition is
stated only for a CM field \(F\), compatible scalar structures on \(A\), and
finite-dimensional \(W\), as in the target `CMHarrisTowerSemisimpleHeckeModelStatement`.

`CMHarrisComplexBettiTowerSemisimpleStatement D C ρ` is the proposition: if every nonzero
element of \(A\) is a unit, then for every algebra structure of \(\mathbb C\) over \(K\)
(that is, every embedding \(K \to \mathbb C\)), every finite type \(I\) and every degree
\(i\), the representation

```
(towerAction (cmHarrisComplexBettiLevelCohomology D C ρ I i)
  (isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ I i)).V.representation
```

of the finite-adelic points \(G(\mathbb A_f)\) = `D.rationalInvolution.FiniteAdelicPoints`
is semisimple in the sense of `Representation.IsSemisimpleRepresentation`: every
subrepresentation has a complement.

Here `cmHarrisComplexBettiLevelCohomology D C ρ I i` is the presheaf on small levels
\(V\) given by \(\mathbb C \otimes_K (I \to H^i(\mathrm{Sh}_V(\mathbb C), W))\), where
\(H^i(\mathrm{Sh}_V(\mathbb C), W)\) is `cmHarrisBettiCohomology`, the cohomology of the
complex points at level \(V\) with coefficients in the local system defined by `ρ`, and
the transition maps are the componentwise pullbacks `cmHarrisBettiPullback`. Level
elements act trivially, and `towerAction` forms the colimit over levels with its smooth
action of \(G(\mathbb A_f)\):
\[
  \varinjlim_V \; \mathbb C \otimes_K \bigl(I \to H^i(\mathrm{Sh}_V(\mathbb C), W)\bigr).
\]
The hypothesis that every nonzero element of \(A\) is a unit says that \(A\) is a
division algebra; the conclusion has no hypothesis on `ρ` and allows every degree \(i\).

## Source

For a division algebra the Shimura varieties are compact, and the statement is a
consequence of Matsushima's formula. Borel and Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, 2nd ed., §VII.5 (printed
pp. 147–148), take a cocompact discrete subgroup \(\Gamma\) of a real reductive group
\(G\), with maximal compact subgroup \(K\), and a finite-dimensional \(G\)-module
\(E\). Their Theorem VII.5.2(1) (printed p. 148) decomposes the cohomology as the
algebraic direct sum
\[
  H^*(\Gamma; E) = \bigoplus_{\pi \in \hat G} m(\pi, \Gamma)\,
  H^*(\mathfrak g, K; H_{\pi,0} \otimes E)
\]
over the irreducible unitary representations \(\pi\) of \(G\) on Hilbert spaces
\(H_\pi\), where \(m(\pi, \Gamma)\) is the multiplicity of \(\pi\) in
\(L^2(\Gamma\backslash G)\) and \(H_{\pi,0}\) is the \((\mathfrak g, K)\)-module of
\(K\)-finite vectors of \(H_\pi\).

Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §1 (printed pp. 654–655), works with a division algebra and a
sufficiently small compact open subgroup \(K\) of \(G(\mathbb A_f)\). He takes a
representation \(\xi\) of \(G\) on a finite-dimensional vector space over a number field
\(L\), irreducible over \(\bar L\), with its local system \(\mathcal F\) on
\(S_K(\mathbb C)\), and an admissible representation \(\pi_f\) of \(G(\mathbb A_f)\) on an
\(L\)-vector space, irreducible over \(\bar L\). He writes \(W^i(\pi_f)\) for the
\(L\)-vector space
\(\operatorname{Hom}_{\mathcal H_L}(\pi_f^K, H^i(S_K(\mathbb C), \mathcal F))\) of
homomorphisms of modules over the Hecke algebra \(\mathcal H_L\) of compactly supported
\(K\)-bi-invariant \(L\)-valued functions on \(G(\mathbb A_f)\), from the
\(K\)-invariants of \(\pi_f\) to the cohomology. For every embedding of \(L\) in
\(\mathbb C\) he states Matsushima's formula, citing Borel–Wallach VII.5.2, as
\[
  W^i(\pi_f) \otimes_L \mathbb C \cong \bigoplus_{\pi_\infty}
  m(\pi_{f,\mathbb C} \otimes \pi_\infty)\, H^i(\mathfrak g, K_\infty;
  \pi_\infty \otimes \xi_{\mathbb C}),
\]
the sum over the irreducible admissible representations \(\pi_\infty\) of \(G(\mathbb R)\),
with \(m(\pi)\) the multiplicity of \(\pi\) in the space of automorphic forms with its
central character. This is the fixed-level multiplicity form of the formula, for
absolutely irreducible \(\xi\) and \(\pi_f\).

Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, fix in
§I.7 (printed p. 55) a pairing on \(V \otimes \mathbb A^\infty\) and write \(G\) for the
corresponding group over the finite adeles \(\mathbb A^\infty\). For each real embedding
\(\tau^+ : F^+ \to \mathbb R\) this pairing extends to a pairing on \(V \otimes \mathbb A\)
with invariants \((1, n - 1)\) at \(\tau^+\) and \((0, n)\) at the other infinite places,
which arises from an element of their algebra \(B\). It defines a group over
\(\mathbb Q\) (written \(G_{\tau^+}\) here), and because the pairing extends the one
defining \(G\), its points over \(\mathbb A^\infty\) are \(G(\mathbb A^\infty)\). In
§III.1 (printed p. 91) they choose an embedding \(\tau : F \to \mathbb C\); it defines
the complex points \(X_{U,\tau}(\mathbb C)\) of \(X_U\), and they write \(G_\tau\) for the
group attached to the restriction \(\tau|_{F^+}\). On printed p. 92 they write
\(G_\tau(\mathbb R)^+ = \nu^{-1}(\mathbb R^\times_{>0})\) for the subgroup of
\(G_\tau(\mathbb R)\) of elements with positive multiplier \(\nu\); in the display below
\(G_\tau(\mathbb Q)^+ = G_\tau(\mathbb Q) \cap G_\tau(\mathbb R)^+\). They let
\(U_\tau\) be the centralizer in \(G_\tau(\mathbb R)^+\) of a point of the conjugacy
domain \(\mathfrak H_\tau \cong G_\tau(\mathbb R)^+/U_\tau\), and \(\tilde U_\tau\) a maximal
compact-mod-centre subgroup of \(G_\tau(\mathbb R)\) containing \(U_\tau\). Then
\(X_{U,\tau}(\mathbb C)\) is a disjoint union of \(\# \ker^1(\mathbb Q, G_\tau)\) copies of
\[
  G_\tau(\mathbb Q)^+\backslash \bigl(G(\mathbb A^\infty)/U \times
  G_\tau(\mathbb R)^+/U_\tau\bigr) \cong
  G_\tau(\mathbb Q)\backslash \bigl(G(\mathbb A^\infty)/U \times
  G_\tau(\mathbb R)/\tilde U_\tau\bigr),
\]
and the right action of \(G(\mathbb A^\infty)\) on the inverse system of the \(X_U\) is
right translation on the factor \(G(\mathbb A^\infty)\). The Introduction (printed p. 4)
fixes an isomorphism \(\mathbb C \cong \bar{\mathbb Q}_\ell\), and §III.2 (printed p. 100)
uses it as \(\iota : \bar{\mathbb Q}_\ell \to \mathbb C\). A representation \(\xi\) of
\(G\) over \(\bar{\mathbb Q}_\ell\) gives, through \(\iota\), the representation \(\iota(\xi)\) over
\(\mathbb C\) and the locally constant sheaf \(\mathcal L^{\mathrm{top}}_{\iota(\xi)}\) on
\(X_{U,\tau}(\mathbb C)\). On printed p. 103 they write Matsushima's formula, with the
subgroup \(U_\tau\) as printed there, as
\[
  \varinjlim_U H^i(X_{U,\tau}(\mathbb C), \mathcal L^{\mathrm{top}}_{\iota(\xi)}) \cong
  \bigoplus_\pi \pi^\infty \otimes H^i(\operatorname{Lie} G_\tau(\mathbb R), U_\tau,
  \pi_\infty \otimes \iota(\xi))^{\# \ker^1(\mathbb Q, G_\tau)},
\]
the sum running over the irreducible constituents \(\pi\) of the space of automorphic
forms on \(G_\tau(\mathbb Q)\backslash G_\tau(\mathbb A)\), each with its multiplicity.
They conclude that \(H^i(X, \mathcal L_\xi)\) is a semisimple
\(G(\mathbb A^\infty)\)-module. In the Library's charted setting the group \(G\) is the
similitude group of `D.rationalInvolution`, whose finite-adelic points
`D.rationalInvolution.FiniteAdelicPoints` play the role of \(G(\mathbb A^\infty)\).

The Lean statement is derived from this adelic decomposition of the whole tower, not from
the fixed-level formula. It allows arbitrary finite-dimensional algebraic coefficients:
the complexification of `ρ` along an embedding \(K \to \mathbb C\) is a finite direct sum
of irreducible algebraic representations, cohomology is additive in the coefficients, and
a direct sum of semisimple representations is semisimple. A finite product of copies of a
semisimple representation is semisimple, which gives the factor \(I\).

The statement is about the colimit built from the Library's level presheaves, with its
action of \(G(\mathbb A_f)\) defined by `towerAction`; identifying it with the cohomology
of the adelic quotient that the sources decompose is part of a proof.
