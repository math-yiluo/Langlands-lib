# Automorphic multiplicities from a discrete decomposition

Let \(GG\) be the Harris similitude group, \(\chi_0\) a character of the
positive real scalars \(\mathbb R_{>0}\), and \(\mathcal A_{\chi_0}\) the
automorphic forms on which \(\mathbb R_{>0}\) acts by \(\chi_0\)
(`automorphicCharacterForms`, with the actions of \(K_\infty\),
\(\mathfrak g_{\mathbb C}\) and \(GG(\mathbb A_f)\)). Suppose
\(\mathcal A_{\chi_0}\) is the internal direct sum of the images of injective
maps
\[
\Psi_t : (P_t)_K\otimes U_t\to\mathcal A_{\chi_0}\qquad (t\in T)
\]
intertwining the three actions, where each \((P_t)_K\) is an irreducible
\((\mathfrak g_{\mathbb C},K_\infty)\)-module and each \(\sigma_t\) on \(U_t\)
is an irreducible representation of \(GG(\mathbb A_f)\). This is the shape of
the decomposition of the discrete spectrum into irreducible automorphic
representations \(\pi_\infty\otimes\pi_f\) used in Matsushima's formula
(Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), VII.5). The
file shows that, for
a real representation \(Q\) with irreducible \(Q_K\) whose central character
is \(\chi_0\) on \(\mathbb R_{>0}\) and an irreducible admissible \(\pi\) of
\(GG(\mathbb A_f)\), the automorphic multiplicity \(m(Q,\pi)\)
(`automorphicMultiplicity`, the dimension of the space of maps
\(Q_K\otimes\pi\to\mathcal A\) intertwining the three actions) is the number
of \(t\) with \(Q\) infinitesimally equivalent to \(P_t\) and
\(\sigma_t\cong\pi\).

## Statements

In the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`:

* `AutomorphicOperatorIndex`, `characterFormOperators D C χ₀`: the operators of
  \(K_\infty\), \(\mathfrak g_{\mathbb C}\) and \(GG(\mathbb A_f)\) on
  \(\mathcal A_{\chi_0}\) as one family.
* `realTensorOperators P σ`: the same index acting on \(P_K\otimes U\), by
  \(K_\infty\) and \(\mathfrak g_{\mathbb C}\) on the first factor and by
  \(\sigma\) on the second; `realTensorOperators_intertwining` says that a map
  intertwining the three actions separately intertwines this family.
* `characterFormIntertwiners χ₀ P σ`: the intertwiners
  \(P_K\otimes U\to\mathcal A_{\chi_0}\) of these families.
* `automorphicMultiplicitySpace_apply_mem`, `automorphicMultiplicityEquiv χ₀ Q hω hχ₀ π`:
  if the central character \(\omega\) of \(Q\) restricts to \(\chi_0\) on
  \(\mathbb R_{>0}\), every multiplicity map \(Q_K\otimes U\to\mathcal A\)
  takes values in \(\mathcal A_{\chi_0}\), and the multiplicity space is
  linearly equivalent to `characterFormIntertwiners χ₀ Q π`.
* `finrank_characterFormIntertwiners_eq_card χ₀ P σU Ψ hinj hint hΨ hP hσ Q hQ π hπa hπi S hS`:
  with the decomposition data above, \(Q_K\) irreducible, \(\pi\) irreducible
  admissible, and a finite set \(S\) with
  `hS : ∀ t, t ∈ S ↔ Q.IsInfinitesimallyEquivalent (P t) ∧ Nonempty (π.Equiv (σU t))`,
  the intertwiners \(Q_K\otimes\pi\to\mathcal A_{\chi_0}\) form a space of
  dimension \(|S|\).
* `automorphicMultiplicity_eq_card`: under the same hypotheses and the central
  character condition, `automorphicMultiplicity D C Q π = S.card`.

## Proofs

*Values in \(\mathcal A_{\chi_0}\).* An element \(a\in\mathbb R_{>0}\) lies in
\(K_\infty\) (`positiveRealScalarStabilizer`) and acts on \(Q_K\) by
\(\omega(a) = \chi_0(a)\); a multiplicity map \(f\) intertwines the
\(K_\infty\)-actions, so \(a\cdot f(v) = f((a\otimes 1)v) = \chi_0(a) f(v)\).
The linear equivalence restricts the codomain and is inverted by composing with
the inclusion \(\mathcal A_{\chi_0}\subseteq\mathcal A\).

*The count.* The data \((\Psi_t)\) give a locally finite decomposition of
\(\mathcal A_{\chi_0}\) whose inclusions intertwine the operator families
(`HarishChandraPair.internalDecomposition`, from
`Langlands.Shimura.RelativeCohomologyHeckeDecomposition`). For each \(t\),
Schur's lemma for the finite parts (`exists_gkIntertwiner_line`) gives
\(\varphi_t : Q_K\to(P_t)_K\) spanning the intertwiners, nonzero exactly when
\(Q\) is infinitesimally equivalent to \(P_t\), and Schur's lemma for
\(GG(\mathbb A_f)\) (`exists_intertwiner_line`, which uses the admissibility
of \(\pi\)) gives \(\psi_t:\pi\to\sigma_t\), nonzero exactly when
\(\pi\cong\sigma_t\). By Schur's lemma for tensor products
(`TensorProductSchur.exists_eq_smul_map`) every intertwiner
\(Q_K\otimes U'\to(P_t)_K\otimes U_t\) is a multiple of
\(\varphi_t\otimes\psi_t\), and \(\varphi_t\otimes\psi_t\ne 0\) exactly when
both factors are nonzero (`TensorProductSchur.map_ne_zero_iff`), i.e. exactly
for \(t\in S\). The count of intertwiners into a locally finite direct sum
(`LocallyFiniteDecomposition.finrank_operatorIntertwiners_eq_card`) gives
dimension \(|S|\).
