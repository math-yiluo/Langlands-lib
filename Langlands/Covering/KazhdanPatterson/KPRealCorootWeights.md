# The root power character on a lifted one-parameter coroot

The root power expression of Kazhdan and Patterson (§II.1, p. 110) involves
the \(n\)-th power of a coroot lift \(a(t)\) and its commutator with a
coordinate sign lift. When the lifts form a one-parameter subgroup,
\(a(t)=a(t/n)^n\). The commutator of \(a(t/n)\) with the sign lift lies in
the central kernel because their projections are diagonal. The power
law for central commutators and the exponent of the kernel imply that the
commutator of \(a(t)\) with the sign lift is trivial. The root power element
is therefore \(a(t)^n=a(nt)\).

`kpRealPositiveCorootPower` applies this identity to the positive coroot
used by the real angle chart. The place model inserts a diagonal matrix
by inserting each diagonal unit into the ideles at that place. This
comparison follows by checking the finite projection and the infinite
components. For the chart, the two nontrivial units are
\(\exp(t)\) and \(\exp(-t)=\exp(t)^{-1}\), which give the required coroot.

The root power character is defined in [Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/).
