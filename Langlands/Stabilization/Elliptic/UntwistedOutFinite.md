# Finiteness of the outer automorphisms of an untwisted endoscopic datum

`UntwistedOutFiniteStatement` concerns a matrix L-group `L` (`Langlands.Endoscopy.Generic.MatrixLGroup`) over a topological group $W$, whose dual group $\hat G$ = `L.dual` $\subset\mathrm{GL}_n(\mathbb C)$, $n$ = `L.n`, satisfies two hypotheses:

* $\hat G$ is Zariski closed (`MatrixLGroup.Algebraic`): every invertible matrix at which all polynomials in the matrix entries vanishing on $\hat G$ also vanish lies in $\hat G$;
* every normal subgroup of $\hat G$ consisting of unipotent matrices (elements $g$ with $g-1$ nilpotent) is trivial.

The field `MatrixLGroup.connected` makes $\hat G$ connected in the classical topology. So $\hat G$ is a connected complex reductive group in a faithful matrix realization.

For every cocycle `a` and every endoscopic datum `D : EndoscopicDatum L.untwisted a` of the untwisted datum `L.untwisted` (module `Langlands.Endoscopy.Data.Basic`), the statement asserts that the group `D.Out` is finite and that `Nat.card D.Out ≤ n ^ n`. Here `D.Out` is the quotient of the group `D.aut` of self-equivalences of `D` by the subgroup `D.outKernel` of those acting on the endoscopic dual group $\hat G'$ = `D.dual` by an inner automorphism of $\hat G'$. It is the image of (2.1.8) of Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999), §2.1, printed p. 19.

## Mathematical origin

The finiteness is in Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51 (1984), §7.2, printed p. 630 (PDF p. 20). There the group $\mathrm{Aut}(s,\rho)$ of automorphisms of an endoscopic datum is an algebraic subgroup of $\hat G$ with identity component $\hat H$, so $A(s,\rho)=\mathrm{Aut}(s,\rho)/\hat H$ is finite. By (7.6.1) on printed p. 631 it is isomorphic to the group $A(H,s,\eta)$ of outer automorphisms of the corresponding endoscopic triple, whose order is $\lambda$ in §8.1, printed p. 632. Since `D.dual` lies in `D.outKernel` (`EndoscopicDatum.dual_le_outKernel`), `D.Out` is a quotient of `D.aut`/`D.dual`, which is the matrix form of $A(s,\rho)$.

The bound $n^n$ is an internal matrix estimate, the one asserted by `OuterFiniteStatement` in the module `Langlands.Stabilization.Coefficient.Outer`. After a maximal torus of $\hat G'$ is diagonalized, an element normalizing it permutes the diagonal weights. Each row of the invertible matrix has a nonzero entry, and its column records which weight occurs in that row after conjugation.

Compared with `OuterFiniteStatement`, the hypotheses here bear on the ambient dual group $\hat G$ instead of $\hat G'$, and only untwisted data are considered. The intended argument uses a maximal torus of $\hat G$ that contains $\tilde s$ and therefore lies in $\hat G'$. Conjugacy of maximal tori in a connected reductive group is Conrad, *Reductive group schemes* (2014), Theorem 1.1.19, p. 14.

The module states the theorem and does not prove it.
