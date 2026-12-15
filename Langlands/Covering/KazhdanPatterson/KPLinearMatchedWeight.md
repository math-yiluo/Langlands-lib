# Simultaneous linear weights for arbitrary covering tests

`KPLinearMatchedWeight` specifies the linear restricted weight of the class coming from each member of `KPSphericalCuspidalFamily`. Fix the finite set $V$, local splittings, Haar measures and covering tests $\tilde f_p$. The same family of linear tests in completion coordinates must work for all compatible local components and character lifts and all infinite kernels $g$, functions $d$ and levels $t$. For the linear index $S$ of the member and the chosen covering representations $\tau_p$, the required value is

$$
\left(\mathbf{1}_{d(S)=t}\prod_{p\in V}\operatorname{tr}\tau_p(\tilde f_p)\right)
\operatorname{tr}(\mathrm{kpLinearInfiniteOperator}(S,g)).
$$

`kpLinearMatchedWeight` proves existence in rank $r+1>1$ under Mezo's first assumption and the prescribed Steinberg defect identities. It allows arbitrary Schwartz–Bruhat tests on the covers. At a finite place `kpLinearTraceTransfer_all` specializes `kpMatchedLiftTrace` with the local kernel character, the inverse Hilbert pairing and the faithful coefficient character. It takes `kpLinearCompletionHaar` as the linear measure so that the resulting tests use the restricted product normalization. `kpLinearMatchedTests` chooses the family place by place. Applying `kpLinearWeight_of_transfer` then gives the displayed formula. This argument computes the specified coefficients independently of the comparison of global trace sums.
