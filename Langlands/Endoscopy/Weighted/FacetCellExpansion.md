# The cell expansion of a parabolic orbital integral

This module states the decomposition of an orbital integral over
\(T_z\backslash G(F)\) along the cells \(Q(F)n_jK\) of a double coset
decomposition, for an integrand that carries the face weight \(v^Q_M\) of a
rational parabolic \(Q=LN\) and a left \(Q(F)\)-invariant factor. Each cell
contributes the left side of Waldspurger's Lemma 5.4 at the representative
\(n_j\). This is the step from the integral \(J_{v',\Sigma_Q,\Sigma_{S'}}\) to
the expansion (14) in the proof of Proposition 6.9, which follows "the same
computation as in the proof of Lemma 5.3" (Waldspurger, *Endoscopie et
changement de caractéristique : intégrales orbitales pondérées*, Ann. Inst.
Fourier 59 (2009), no. 5, §6.9, proof of Proposition 6.9, formula (14), and
§5.3). The file states the result as the proposition `CellExpansionStatement`
and does not prove it.

## Notation

As in `FacetInheritedParabolic` and `FacetDoubleCosets`:
`Y : Inherited t S W v₀ e P` is the inherited datum with ambient group
`Y.C.G`, Levi `Y.M.G` and inclusion `Y.i`; `J : Y.Parabolic T q` is a rational
parabolic \(Q=LN\) of `Y.C.G` with Levi map `J.l : L ⟶ G`, `J.j : M ⟶ L` and
unipotent radical map `J.unipotent : N(F) → G(F)`; `U : Y.At Z` is a position
with compact open subgroup \(K=\) `U.compact.K` and inflated test
`Y.f.inflate (U.compact.range_eq d) φ` of a function `φ` on the graded
quotient `t.grade v d`. `J.heightVector g` is the height \(H_Q(g)\) as a
vector of the flat `t.flat e T`, and `J.weight z hL g a` is the face weight
\(v^Q_M\) at \(a\,g\) for \(a\) in the quotient by the centralizer of \(z\) in
\(L\).

## Contents

- `Inherited.Parabolic.leviMass J U n`: the mass of
  \(L(F)\cap nKn^{-1}\), that is of \(\{l\in L(F) : n^{-1}ln\in K\}\), for the
  Haar measure `RationalLie.groupHaar J.model` of \(L(F)\) normalized by its
  integral model.

- `Inherited.Parabolic.orbitWeight J z hz hL`: the function
  \(g\mapsto v^Q_M(g)\), that is `J.weight z hL g` at the class of \(1\),
  descended to the orbit quotient \(T_z\backslash G(F)\). It descends because
  left translation by \(m\in M(F)\) moves every vertex by the same vector
  (`LocalParabolics.vertex_mul`) and the weight only sees differences of
  vertices.

- `Inherited.Parabolic.orbitDescend J z hz Φ hΦ`: a function `Φ` on \(G(F)\)
  with `hΦ : ∀ l b g, Φ (map J.l l * J.unipotent b * g) = Φ g` (left
  \(Q(F)\)-invariance), descended to \(T_z\backslash G(F)\). The stabilizer of
  \(z\) lies in \(M(F)\subset L(F)\) by `hz`.

- `Inherited.Parabolic.orbitIntegral J z hz hL m U φ Φ hΦ`: the integral
  \[
  D^G(z)\int_{T_z\backslash G(F)} f(g^{-1}\cdot z)\,v^Q_M(g)\,\Phi(g)\,dg
  \]
  against the orbit measure `m.ν`, where \(f\) is the inflated test and
  \(D^G(z)\) is `lieDiscriminantFactor` of the image of \(z\) in `Y.C.G`.

- `CellExpansionStatement`: let `r : ∀ j, Inherited.Representative i (a j)`,
  `j : Fin b`, be representatives whose cells partition \(G(F)\) and whose
  moved compacts are compatible with the Levi projection (`J.Cells i r`). Let
  `z` be regular (`Y.M.RegularIn R z`) with stabilizers in \(M\) and in \(L\)
  (`hz`, `hL`), let `m` and `mL` be orbit measures on \(T_z\backslash G(F)\)
  and \(T_z\backslash L(F)\), and let `du` be a Haar measure on \(N(F)\). Let
  `Φ` be left \(Q(F)\)-invariant and let `χ : Fin b → t.flat e T → ℂ` satisfy
  \(\Phi(n_jx)=\chi_j(H_Q(n_jx))\) for every \(j\) and \(x\in K\). If the
  integrand of `orbitIntegral` is integrable for `m.ν`, then
  \[
  \texttt{orbitIntegral}=\sum_j \operatorname{mes}\bigl(L(F)\cap
  n_jKn_j^{-1}\bigr)^{-1}\,I_{Q,n_j}(\varphi,\chi_j),
  \]
  with \(n_j=\) `(r j).n` and \(I_{Q,n}=\) `J.integral z hL mL du U n χ φ`, the
  left side of Lemma 5.4 (module `FacetInheritedParabolic`).

## Relation to the source

Waldspurger's constant is
\(c(n')=\operatorname{mes}(U_{S'}\cap\operatorname{Ad}(n')K)^{-1}
\operatorname{mes}(R'\cap\operatorname{Ad}(n')K)^{-1}\), with an integral over
the unipotent radical. `Inherited.Parabolic.integral` already divides by the
unipotent mass `J.radicalMass U n du`, so only the Levi mass appears in the
statement, and the right side does not depend on `du`. In the source the
group of the statement is the centralizer \(G'\) with the parabolic \(S'\),
the factor \(\Phi\) is the integral over \(x\in G_{d,v}\) of the function
\(u^G_Q\) in (14), and \(\chi_j\) is the function \(\chi\) computed in
(15)–(17); the statement takes \(\Phi\) and \(\chi_j\) as inputs.

## Proof route

The intended proof applies `ParabolicCellStatement` (module `ParabolicCell`)
to each cell, with the moved compact `(r j).moved.compact.K` (by
`Inherited.Parabolic.mem_cell` the cell of \(n_j\) is
\(Q(F)\,(n_jKn_j^{-1})\,n_j\)) and the constant
\(\operatorname{mes}(L\cap n_jKn_j^{-1})\operatorname{mes}(N\cap
n_jKn_j^{-1})\). Conjugation \(x\mapsto n_j^{-1}xn_j\) carries
\(n_jKn_j^{-1}\) to \(K\) and preserves the Haar measure of \(G(F)\) because
\(n_j\) is integral. On the cell, `orbitDescend` equals
\(\chi_j(H_Q(n_jx))\) by the left \(Q(F)\)-invariance and the hypothesis on
`Φ`. The cells are disjoint open sets covering \(G(F)\), and Fubini's theorem
applies by the integrability hypothesis.
