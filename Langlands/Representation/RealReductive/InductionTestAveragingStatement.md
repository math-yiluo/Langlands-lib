# Averaging ambient tests into smooth induction

`InductionTestAveraging` fixes a unitary representation $\sigma$ of the zero Levi, a complex induction parameter $\nu$, a vector $v$ in the representation space, and a left invariant measure finite on compact sets on the inducing subgroup $S$. Let $\Omega$ be any open subset of the units of the ambient real algebra. For smooth complex tests compactly supported in $\Omega$, the formula
$$
A(\varphi)(g)=\int_S \varphi(gs)\,\operatorname{inducingRep}(\sigma,\nu,s)v\,d\mu(s)
$$
defines a continuous complex-linear map into the Fréchet space of smooth induced sections. Here $gs$ is evaluated through the embedding of the group in the units.

This extends the real test construction in `InductionAveragedSection` to a continuous operator. Its purpose is to pull continuous linear functionals on smooth induction back to distributions on the ambient algebra.
