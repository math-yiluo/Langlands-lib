# Change on a symmetric root orbit

`norm_change` transfers two forms on a rational space through a common linear identification with a quadratic field $L/E$. Their diagonal values there are a linear functional $\ell$ applied to the norm and to the norm scaled by $t$, respectively. The finite extension $E$ carries its module topology and its spectral valuation. In an $E$-basis of $L$ both coordinate maps are continuous by restriction of scalars to $F$, so the module topologies on $L$ agree.

The induced additive character of $E$ sends $x$ to $\psi(\ell(x)/2)$. If it were trivial, the first half phase would be identically one. Polarizing and varying scalar multiples would contradict nondegeneracy on the nonzero space. Thus `Theta.weilIndex_mul_norm_shrink` applies. Invariance under the linear identification gives the desired comparison on the original space.

For `symmetric_change`, take $L$ to be the root field, $E$ the fixed field of the swap, and $e$ the orbit equivalence. Use $\ell(x)=B(e(1),e(x))$. The scalar transfer in `RootOrbit` gives the norm in this expression for the diagonal of $B$. The endomorphism in the second argument acts in each root coordinate by the corresponding ratio of root values. Equivariance of the ratio gives the scaled norm for the second form. The norm criterion of `RootOrbit` identifies the resulting sign.
