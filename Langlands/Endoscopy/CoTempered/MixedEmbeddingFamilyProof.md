# Maximality and the two mixed embeddings in a fixed family

`mixedEmbeddingFamily` proves `MixedEmbeddingFamilyStatement`. The statement comes from the Jacquet argument in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, p. 132. The proof has three parts, one for each conjunct of the conclusion.

## Maximality

Take a length $e>d$ with the same parity as $d$. Since $2\le d$ (`C.hd`), we get $d+2\le e$. First we show that the tempered operator `I.T.jac C.ρ e` kills the atom of the swapped tempered occurrence `I.swap.occ`. There are two cases.

- If $e>t$, then `C.absent` says that the block $(\rho,e)$ is absent from the chain parameter. By `I.swap.param` this parameter is the parameter of `I.swap.occ`, so the hypothesis on absent blocks gives the vanishing.
- If $e\le t$, then `C.mem` puts both $(\rho,e)$ and its predecessor $(\rho,e-2)$ in the parameter of `I.swap.occ`, and `I.T.top` supplies top-derivative data `T` at $(\rho,e)$. To use the criterion `JacquetSpectrum.Top.vanishing_iff`, we show that the two tempered generator values at $e$ and $e-2$ differ. Suppose they were equal. `I.swap.values` writes each chain value `c.X.p₀` as a correction factor `correction c.X.φ₀ C.ρ` times the tempered generator value. The correction factor depends only on the parity of the length, so it is the same at $e$ and $e-2$, and it is nonzero. The alternation `C.signs` says the chain value at $e$ is minus the chain value at $e-2$. So the product of the correction factor and the generator value at $e$ would equal its own negative, hence be zero. The generator value would then be zero, which contradicts `TableOcc.gen_sq`: the generator value squares to one. So the full derivative `I.T.spectrum.system.deriv C.ρ e` vanishes. `JacquetSpectrum.Top.none_iff` turns this into vanishing of the power of `I.T.jac C.ρ e` whose exponent is the multiplicity of $(\rho,e)$. That multiplicity is one by `C.single`, so the operator itself kills the atom.

Next we transfer this to the negative operator. `JacquetHead.preimage`, together with `c.mark.inducing`, shows that the inverse of the Aubert permutation `I.run.U` sends the code of `I.swap.occ` to `c.inducingClass`. `I.run.commute e` says that `I.run.U` intertwines `I.run.N e` with `I.T.jac C.ρ e`. Applying `ECR.AubertDerivative.power_zero_iff` with exponent one to the inverse relation `ECR.AubertDerivative.symm` then shows that `I.run.N e` kills the atom of the inducing class.

## The two embeddings

For the positive induction we unpack `JacquetProjection.Data` from `FamilyPositive`, and for the negative induction from `FamilyNegative`. In both cases `jacquetProjection` applies with multiplicity $(m-1)!$, which is positive by `Nat.factorial_pos`. The required equalities between each word and a single term are the fields `A.positive` and `A.negative` of `MixedSelect.FamilySelected`. The projected quotient then gives a nonzero intertwiner from the relevant irreducible into each specified induction, which is the `Occurs` conclusion.
