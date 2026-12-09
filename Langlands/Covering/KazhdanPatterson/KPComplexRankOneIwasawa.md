# The disk coordinate of the complex rank-one Iwasawa decomposition

`KPComplexRankOneIwasawaStatement` writes the product of the rank-two permutation matrix and upper root transvection as a diagonal, an upper transvection, and the disk matrix. This is the matrix calculation used to put the complex simple-reflection integral of Kazhdan–Patterson, *Metaplectic forms* (1984), §I.6, in compact coordinates.

For \(x=\rho z\) with \(\rho=|x|\) and \(|z|=1\), put \(R=\sqrt{1+\rho^2}\), \(v=Rz\), and \(y=z/R\). The diagonal is \(\operatorname{diag}(-1/v,v)\), the upper transvection has entry \(-x\), and the disk matrix has rows \((a,-y)\) and \((\bar y,a)\) with \(a=\sqrt{1-|y|^2}\). The Lean proof uses \(a=\rho/R\) and checks the four entries of the matrix product. The disk matrix is unitary for \(|y|\le 1\). Its entries are continuous and are \(C^2\) on the disk of radius one half.
