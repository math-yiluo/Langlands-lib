# Perfectness of the function–form block of the Poincaré cross tensor

Let \(R\) be an Artinian local \(\mathbb Q\)-algebra with residue field \(k\). Let
\(A\) be an abelian scheme over \(R\) with dual \(B\) and Poincaré bundle
\(\mathcal P\), and let \(U\), \(V\) be finite affine covers. Write \(Q\) for
\(\operatorname{structureH1}(A,U)\) and \(G\) for
\(\operatorname{closedForms}(B,V)\).

`tensorContraction_bijective_functionFormBlock`: let
\(t\in H^1(A,U)\otimes H^1(B,V)\) have cross cup product refining to the first
Chern class of \(\mathcal P\), and write
\(t=(\iota_A\otimes1)(u)+(1\otimes\iota_B)(v)\). Assume
\(\operatorname{rank}G=\operatorname{rank}Q\). Then the contraction
\(Q^\vee\to G\) of the block \(\beta=(\pi_A\otimes1)(v)\in Q\otimes G\) is
bijective.

## Proof

Both modules are finite free: \(Q\) by `structureH1_free_artinian` and
`structureH1_finite`, \(G\) by `closedForms_finite_free`. By
`tensorContraction_bijective_of_comm` it suffices to show that the contraction
\(\Psi\colon G^\vee\to Q\) of the interchanged tensor is bijective.

Take the cover \(U'\) of the reduction \(A_k\) from
`exists_residueCover_crossResidue_eq`. Let \(E\) be
\(\operatorname{structureH1}(A_k,U')\), and let red be `residueStructureMap`, which
is additive and semilinear along \(R\to k\). The criterion
`bijective_of_reduction_surjective_of_addHom` needs three facts.

- \(\operatorname{rank}G^\vee=\operatorname{rank}Q\). This is the rank hypothesis
  together with the linear equivalence \(G\cong G^\vee\) determined by a
  chosen basis of the free module \(G\) (`Module.Basis.toDualEquiv`).
- \(\dim_kE=\operatorname{rank}Q\). This holds because
  `structureH1ResidueEquiv` identifies \(E\) with \(k\otimes_RQ\).
- Every \(y\in E\) has the form \(\operatorname{red}(\Psi\psi)\). Let
  \(\tau=\Phi_{U'}^{-1}(y)\). Lift the \(R\)-linear point value
  \(\lambda_{c_\tau}\colon G\to k\) to \(\psi\colon G\to R\), which is possible
  because \(G\) is projective (`Module.projective_lifting_property`). Induction on
  tensors with `crossResidue_tmul` and `residueStructureMap_smul` gives
  \(\operatorname{red}(\Psi\psi)=\operatorname{crossResidue}_{c_\tau}(\beta)\).
  This equals \(\Phi_{U'}(\tau)=y\).
