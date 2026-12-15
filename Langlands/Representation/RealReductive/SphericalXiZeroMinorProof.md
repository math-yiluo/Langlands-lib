# Transfer of the spherical determinant bound

Write $i$ for the inclusion of the norm-one complex Lie algebra in the ambient complex Lie algebra and choose a linear retraction $r$. Let $M$ and $N$ be the ambient and norm-one complex adjoint endomorphisms at $g$. They satisfy $Mi=iN$. Given $KT=NK$, put

$$ A=HK^{-1}rM-K^{-1}r,\qquad B=iKP. $$

Then $AB=(HT-1)P$. Writing $e(X)=iXr$, one has

$$1+BA=1-e(KPK^{-1})+e(KPHK^{-1})M.$$

The proof passes to bases and uses the rectangular matrix identity $\det(1+AB)=\det(1+BA)$. The map $e$ is linear. In a basis obtained by complexifying a real basis, the two coefficients of the affine expression on the right vary continuously with $K,H$ and thus range in a common compact set. In this basis the matrix for $M$ is the complexification of the real adjoint matrix. Applying `sphericalXiAdjointDeterminant` with that compact set proves the bound.
