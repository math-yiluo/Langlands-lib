# Grouping the zero singletons with the residual factor

`InitialZeroTailStatement` is a conditional induction-in-stages step for AGIKMS Lemma 7.2.2(2), pp. 122–124, as used in §7.3. The packed product for a line consists of an optional interval ending at zero and $n$ further singletons at zero. In the application to `InitialPacking.Models.order`, $n$ is the zero derivative order less one if the height $y$ is positive, and is the whole order otherwise.

Take a smaller standard module for $p$ with positive multisegment $M$ and residual class $t$. Assume that every segment of $M$ starts at zero, and that $p$ embeds into the corresponding opposite induction. `positive ρ y M` inserts $[0,y]_ρ$ for $y>0$ and keeps $M$ when $y=0$. `augmented` also includes the $n$ zero singletons, so this auxiliary multisegment need not be positive.

`Data` identifies the source $P$ with an outer parabolic induction on $p$. `Join` identifies that outer induction on the smaller opposite induction with an induction for the opposite of the augmented multisegment. `Pairs` supplies the local GL presentations for adjacent inversions. Finally, when an enumeration ends in the specified $n$ singletons, `Split` identifies its induction with the induction on the remaining prefix and a finite-length admissible unitarizable residual representation. The latter has prescribed multiplicities from $I^n[t]$ at its group index. This hypothesis does not choose a sorted prefix.

Assuming `InitialOrderingStatement`, the conclusion is a separating family `InitialPacking.Ordered` on $P$ with the desired positive insertion and residual support in $I^n[t]$. The statement includes $n=0$ and the empty positive multisegment.
