# Finite sets of spectral evaluations through proper transfer

Arthur, *A stable trace formula III*, §5, Lemma 5.1, pp. 63–66, uses a discrete local expansion on a fixed component and height, with only finitely many parameters needed for the given support. This module derives a sufficient condition for the finite evaluation argument in the recursive discrete system of `RecursiveSlice`. It uses kernels of evaluations to allow cancellations between terms.

## Character data

Fix a family $a(f)$ of adelic tests indexed by $E$, and functions $\varphi(f)$ on a local parameter set $X$. At the current site, grouping map $p$, label $\omega$ and radius $t$, `Sampled` requires the following data.

* A finite set $s\subset X$ such that $\varphi(f)|_s=0$ forces each ordinary discrete character at this radius and grouped label to vanish on $a(f)$.
* A finite set $C$ of proper classes containing the active transfers of every such $a(f)$. This uniform bound on the family in the kernel is an additional hypothesis beyond finiteness for each individual test.
* `SliceNull` at the current parameters, and a family of lifts of the transferred quotient classes at each member of $C$. Each lifted family must itself satisfy `Sampled` with the pushed grouping map and shifted radius.

The lower kernel condition is what permits the use of those lifts in place of the representatives defining the residual sum. Neither linearity of the family nor linearity of $\varphi$ is needed for this step.

## Proof

`Sampled.vanish` takes the union of $s$ with the finite sets obtained inductively at the members of $C$. For a test vanishing on that union, `trace_witness` rules out a nonzero ordinary slice. The proper sum is finite on the test, and each active class belongs to $C$. By `SliceNull.congr` its term uses the same residual value as the chosen lift, which vanishes by induction. Subtraction gives zero for the residual slice, and the two cases of the quasisplit condition give zero for the endoscopic slice.

`Sampled.comparisons` applies this argument to a family coming from one level with the identity grouping map. On that same kernel it gives zero for the difference form, and for the stable form when the group is quasisplit. The existence of the character and transfer data on specific local components remains an input.
