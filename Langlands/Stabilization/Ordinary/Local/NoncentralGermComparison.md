# Comparing the top germs using elliptic centralizer families

`NoncentralGermComparisonStatement` gives a sufficient condition for the
comparison used in Arthur, *A stable trace formula III*, §3, pp. 30–31,
34–35. The descent calculation comes from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.8.1–4,
pp. 409–421, especially III.8.4(1)–(2). The spanning hypothesis below
is a way to use this calculation with filters of distributions. The
intended application is to noncentral semisimple classes. There is no
separate noncentrality condition in the implication.

Work over a nonarchimedean local field of characteristic zero. Fix the
Levi inclusion, comparison data \(C\), centres \(D,U\) on the Levi
and ambient group and a finite family \(m\) of paired intermediate
terms. Suppose that the raw orbital expansion has top map \(g\), with
lower recursion for the Levi inputs \(K\) and maps \(u\). On the
equisingular filter at \(D\), the sum of invariant proper terms must
eventually be the sum of the invariant integral applied after the
ordinary germ at \(D\) and `invariantMiddle m`.

For each Levi datum \(e_i\) assume a system of stable fibres \(B_i\)
with parameter map \(d_i\) satisfying `FibreGermMap`. On its
equisingular filter over \(D\) assume `TargetGermCharts` for the
ambient stable extensions with lower and top maps \(R_{ij},h_{ij}\)
and `ProperGermFibres` for the lower maps and \(m\). Write \(a_i\)
for the endoscopic weighted sum of the \(h_{ij}\) with the matrix
centre index of \(e_i\), and \(\tau_i\) for Levi transfer on distributions.

`EllipticGermFamilies` requires, separately for each \(i\), families
\(\delta_r\) of distributions with filters \(\ell_r\) on their
parameter spaces. They have two properties.

* For every choice \(S_r\in\ell_r\), near **each** \(c\) over \(D.c\)
  the whole fibre \(B_i(b)\) for \(d_i(b)\) equisingular lies in the
  sum of the complex spans of \(\delta_r(S_r)\). The neighbourhood
  may depend on the choice and on \(c\).
* Each family admits `EllipticGermDescent` for \(\tau_i\delta_r\)
  and the transferred \(h_{ij}\delta_r\), with the matrix factors.
  This includes `Reduction`, in particular the smaller unipotent
  comparison before output descent in the equal split component case,
  and `Proper` for every slice and lower term.

The conclusions are `IndividualFibreAgreement` for every \(i\), namely
\(a_i(\delta)=g(\tau_i\delta)\) on each nearby allowed stable fibre,
and `PairedGermExpansion` with the same \(g\) in both expansions.
Every other endoscopic expansion with the indicated lower terms has
top map eventually equal to \(g\) on the original equisingular filter,
where the common values belong to the distributions over \(U.c\).
No construction of the generating families, comparison on smaller
groups or existence of the assumed expansions is asserted.
