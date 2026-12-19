# Translation of the inducing representation on a Cayley wall

Fix a theta-stable Cartan with a real root and an inverse Cayley transform to a compact Cartan. Let the split part of the parabolic pair be the noncompact part of the initial Cartan. Write $\beta$ for the root on the compact Cartan and $L$ for `wallLeviForm`.

For a dominant parameter $\lambda$ with $\lambda-\rho$ analytically integral, suppose $\beta$ is simple and pairs to zero with $\lambda$. Put $\mu=2\rho-\beta$. For a finite factor $F$ of bottom weight $-\mu$, `IsWallCoefficientTranslation` asks that

* the upper and lower inducing representations $\sigma,\tau$ have the zero Levi infinitesimal characters of $L(\lambda+\mu)$ and $L\lambda$, respectively, and
* tensoring the upper Harish-Chandra module with the split weight zero factor of $F$ and taking the generalized block for the lower character gives a module equivalent to that of $\tau$.

`translation_normalizedInduction_wall` proves that for a connected ambient group and admissible inducing representations this comparison implies the corresponding translation of the full normalized inductions at split parameter zero. The proof combines `CayleySimpleWallShift`, `InnerCartanTransport` and `ParabolicSplitSpectrum`. The pairing gives the imaginary part of evaluation on the inverse Cayley normal, and compact integrality kills the real part. This applies both to $\lambda$ and to $\mu$. Since the original coroot spans the split part, `splitWallParameter_eq_join` identifies the transported forms of $\lambda+\mu$ and $-\mu$ with extensions by zero of their wall forms. Transporting the weight spaces along the inverse Cayley map gives the remaining input to `IsCartanLeviSplitting.translation_normalizedInduction`. The zero Levi character is computed in any positive system of its compact Cartan, using $L(\lambda+\mu)+L(-\mu)=L\lambda$.

`hasCayleyDecomposition_of_wallCoefficientTranslation` applies the translated wall formula in `CayleyTranslatedWall` when the ambient group also has full real points. It assumes regularity of $\lambda$ on compact roots, the upper wall series for the strict roots of $\lambda+\mu$, irreducible discrete series on both levels and unitarity on the lower level. It gives the Cayley decomposition for the lower induction. The comparison on the zero Levi is a hypothesis.
