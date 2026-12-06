# The adjoint action of the centre of the real points

Let \(GG\) be the similitude group of the Harris–Taylor setting
(`CentralSimpleUnitaryData`, with signature charts \(C\)), \(GG(\mathbb R)\)
its real points, \(\mathfrak g\) its real Lie algebra inside
\(\mathbb R\otimes_{\mathbb Q} A\) and \(K_\infty\) the centralizer of the
Cartan involution (`archimedeanCentralizer`). This file shows that the centre
\(Z\) of \(GG(\mathbb R)\) acts trivially by the adjoint action, and draws the
standard consequence for relative Lie algebra cohomology: a representation of
\(GG(\mathbb R)\) with central character \(\omega\) has no
\((\mathfrak g_{\mathbb C}, K_\infty)\)-cohomology with coefficients in an
algebraic representation \(\xi\) of central character \(\chi\) unless
\(\omega = \chi^{-1}\) (compare Borel–Wallach, *Continuous cohomology,
discrete subgroups, and representations of reductive groups*, Chapter I,
where such vanishing statements follow from Wigner's lemma; here only the
action of \(Z\), which lies in \(K_\infty\), is used).

## Statements

In the namespace `Langlands.Shimura.KottwitzReal`:

* `center_commute_realLieAlgebra D C z hz X`: a central point \(z\) of
  \(GG(\mathbb R)\) commutes in \(\mathbb R\otimes A\) with every \(X\in\mathfrak g\).
* `realAdjoint_eq_one_of_mem_center`: hence \(\operatorname{Ad}(z) = 1\) on
  \(\mathfrak g\).
* `archimedeanPair_ad_of_mem_center D C k hk X`: for \(k\in K_\infty\) central
  in \(GG(\mathbb R)\), the adjoint action of the Harish-Chandra pair
  `D.archimedeanPair C` fixes every \(X\in\mathfrak g_{\mathbb C}\).
* `centerToArchimedeanCentralizer D C`: the inclusion \(Z\to K_\infty\) as a
  group homomorphism (central points lie in \(K_\infty\) by
  `mem_archimedeanCentralizer_of_mem_center`).
* `relativeCohomology_subsingleton_of_centralCharacter_ne D C ρ χ ω hχ P hω hne i`:
  if the coefficient representation of \(\rho\) has central character \(\chi\)
  and the real representation \(P\) has central character \(\omega\ne\chi^{-1}\),
  then `relativeCohomology D C ρ P i`, i.e.
  \(H^i(\mathfrak g_{\mathbb C}, K_\infty; P_K\otimes\xi)\), is zero.

In the namespace `Langlands.Archimedean`:

* `HarishChandraPair.cohomology_subsingleton_of_subsingleton P ρ π q`: relative
  cohomology with coefficients in the zero module is zero.

## Proofs

*Commutation.* In the matrix model `realMatrixEquiv`, \(z\) commutes with
\(\exp(tX)\) for every real \(t\), since \(\exp(tX)\) lies in
\(GG(\mathbb R)\) and \(z\) is central. Differentiating
\(t\mapsto z\exp(tX) - \exp(tX)z\) at \(t = 0\) (the derivative of
\(\exp(tX)\) at \(0\) is \(X\)) gives \(zX = Xz\). The adjoint action
\(X\mapsto zXz^{-1}\) is therefore the identity, on \(\mathfrak g\) and,
by linearity on pure tensors, on \(\mathfrak g_{\mathbb C}=\mathbb C\otimes\mathfrak g\).

*Vanishing.* Write \(z\) for the inclusion \(Z\to K_\infty\). By the
character decomposition of relative cohomology
(`HarishChandraPair.tensorCohomologyCharacterMap_surjective`, from
`Langlands.Representation.Archimedean.RelativeCohomologyCharacter`), which
applies because \(Z\) acts on \(P_K\) by the scalar character and fixes
\(\mathfrak g_{\mathbb C}\) under the adjoint action and commutes with the
coefficient operators, the cohomology of \(P_K\otimes\xi\) is the image of
the cohomology of \(P_K\otimes\xi^{Z,\omega^{-1}}\), where
\(\xi^{Z,\omega^{-1}}\) is the space of vectors on which \(Z\) acts by
\(\omega^{-1}\). Since \(Z\) acts on \(\xi\) by \(\chi\) and
\(\chi(a)\ne\omega^{-1}(a)\) for some \(a\), this space is zero, so the
source cohomology vanishes by `cohomology_subsingleton_of_subsingleton`, and
so does its image. The last lemma holds because every cochain with values in
a zero module is zero.
