# Orthogonal Weil representations from compact torus cocycles

Let $N=s.\mathrm{NO}$ and $r=\lfloor N/2\rfloor$. `Cartan.TorusCocycle.lift` realizes the corrected trace of `ProductRealTorusClasses` by an actual $N$-dimensional real Weil parameter. It uses the normalized plane for each corrected coordinate, retaining only its restriction to the complex subgroup. This normalization is justified by `CircleCocycle.cohomologous_iff` and `character_ofCharacter`.

For a circle cocycle $b$, write $u=b|_{\mathbb C^\times}$. The plane `CircleCocycle.pair` uses `RealPlane.parameter u`. The identities $u(\bar z)=u(z)^{-1}$ and $u(-1)=1$ give the matrices

$$
 z\longmapsto\begin{pmatrix}u(z)&0\\0&u(z)^{-1}\end{pmatrix},\qquad
 j\longmapsto\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

Direct matrix calculation on both components proves that these preserve the symmetric cross pairing `RealPlane.form 1` and have determinant the nontrivial component character. The trace on the other component vanishes.

`Blocks.exists_assembled` and `Parameter.directSumL` give a Weil parameter on the sum of the $r$ planes. The same construction includes $N\bmod 2$ copies of the line on which $j$ acts by $(-1)^r$. Summing the forms proves `lift_parity`. Multiplying the determinants gives the character taking $j$ to $(-1)^r$ in even dimension and the trivial character in odd dimension. These are `lift_det_even` and `lift_det_odd`.

`lift_trace_complex` recovers `standardTrace` on the complex subgroup by summing the block traces. Only the possible middle line contributes on the other component, as `lift_trace_odd` shows. The circle trace therefore satisfies the signed spectrum criterion `lift_circle_iff` for a discrete real sum with given angular factors. This is a general linear realization with an invariant symmetric form. Choosing an oriented conjugator or identifying an ambient pinned embedding requires further data.
