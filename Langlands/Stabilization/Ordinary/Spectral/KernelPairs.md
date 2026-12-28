# Trace interpolation on projected pairs of kernels

The ordinary level characters in Arthur, *A stable trace formula I*, §3, pp. 38–39, and the spectral transfer in §6, pp. 88–89, motivate the following internal test-space lemma. It gives a smaller family on which finite rows in (6.6) can be tested when suitable kernels are available.

Fix a level with its prescribed central character and measures $m$. Given a family of `LevelKernel` with underlying compact kernels $k_i$, `LevelKernel.pairs` is the linear span in the level space of the central projections of

$$
 k_i * k_j * k_i^* .
$$

Here $*$ between factors denotes convolution and the involution uses inversion and complex conjugation. Each generator is `(K i).test (K j).kernel`. Membership in the level space, finiteness of each operator range and invariance of the measure under inversion come from `LevelKernel`. Assume the kernels satisfy `KernelAlgebra` and `KernelAlgebra.Translated`, including point separation and closure of their span under left translation, pointwise products and conjugation.

`match_pairs` starts with a test in the compression for $k_i$. By `LevelKernel.same` it has the same actions as the projected product with some middle test $b$. On unitary classes its action is $A_\pi\pi(b)A_\pi^*$ for $A_\pi=\pi(k_i)$, by projection and integrated convolution. `KernelAlgebra.match_operators` replaces $b$ by a single element of the span of the $k_j$ preserving all these operators on a given finite set of classes. Induction on span membership realizes those actions by an element of `pairs`.

Assume the level actions are traceable. For any class $\pi$, `isolate_pairs` chooses a kernel acting nontrivially on $\pi$ by `KernelAlgebra.detects`. In this compression, `visible_of_full` supplies a nonzero trace and `LevelKernel.interpolate` preserves the corresponding matrix at $\pi$ while killing the matrices at finitely many other specified classes. Matching the actions preserves the ordinary traces. Finally `interpolate_pairs` scales these isolating tests and adds them, realizing arbitrary trace values on a finite set. No density of `pairs` in the full level space is asserted.
