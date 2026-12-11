# Exterior multiplication and contraction on the exterior algebra of the dual

This module, namespace `Langlands.CliffordWigner`, realizes the anticommutation relations
`IsCAR` of `Langlands.Algebra.CliffordWignerIdentity` on the exterior algebra \(\Lambda L^*\) of
the dual of a complex vector space \(L\), and records how these operators interact with the
algebra endomorphisms of \(\Lambda L^*\) induced by linear maps.

## Definitions

- `DualExterior L` is `ExteriorAlgebra ℂ (Module.Dual ℂ L)`, written \(\Lambda L^*\).
- `extMul L φ` is left multiplication \(\varepsilon(\varphi)\omega=\varphi\wedge\omega\).
- `contr L x` is the contraction \(\iota(x)\): Mathlib's left contraction
  `CliffordAlgebra.contractLeft` by the linear form \(\varphi\mapsto\varphi(x)\) on \(L^*\).
  It vanishes on scalars and satisfies
  \(\iota(x)(\varphi\wedge\omega)=\varphi(x)\omega-\varphi\wedge\iota(x)\omega\)
  (`contr_algebraMap`, `contr_ι_mul`).
- `gradeInv L` is the grade involution \(\gamma\) (Mathlib's `CliffordAlgebra.involute`),
  \((-1)^q\) on \(\Lambda^qL^*\).
- `dualExteriorMap B`, for a linear automorphism \(B\) of \(L\), is the algebra automorphism
  \(\Lambda(B^{-*})\) induced by \(\varphi\mapsto\varphi\circ B^{-1}\).
- `transposeMap h`, for a linear endomorphism \(h\) of \(L\), is the algebra endomorphism
  \(\Lambda(h^*)\) induced by the transpose \(\varphi\mapsto\varphi\circ h\).

## Anticommutation relations

`isCAR_extMul_contr`: \(\varepsilon\) and \(\iota\) satisfy `IsCAR`. The relation
\(\varepsilon(\varphi)\varepsilon(\psi)+\varepsilon(\psi)\varepsilon(\varphi)=0\) is
\(\varphi\wedge\psi+\psi\wedge\varphi=0\) (`ExteriorAlgebra.ι_add_mul_swap`), the relation for
two contractions is Mathlib's `CliffordAlgebra.contractLeft_comm`, and the mixed relation is
`contr_ι_mul`.

## Naturality

The statements about \(\iota\) are proved by induction on \(\omega\) through products
\(\varphi\wedge\omega\) (`CliffordAlgebra.left_induction`), using `contr_ι_mul`; those about
\(\varepsilon\) are multiplicativity of the induced algebra maps.

- `dualExteriorMap_ι_mul`, `dualExteriorMap_mul_extMul`, `dualExteriorMap_mul_contr`:
  \(\Lambda(B^{-*})\varepsilon(\varphi)=\varepsilon(\varphi\circ B^{-1})\Lambda(B^{-*})\) and
  \(\Lambda(B^{-*})\iota(x)=\iota(Bx)\Lambda(B^{-*})\). These are the hypotheses of the
  naturality lemmas `mul_lam`, `mul_dLam`, `mul_dOp` of `CliffordWignerIdentity` with
  \(U=\Lambda(B^{-*})\).
- `gradeInv_ι_mul`, `gradeInv_mul_extMul`, `gradeInv_mul_contr`, `gradeInv_mul_self`: \(\gamma\)
  anticommutes with \(\varepsilon(\varphi)\) and \(\iota(x)\), and \(\gamma^2=1\).
- `gradeInv_mul_map`: \(\gamma\) commutes with the algebra endomorphism \(\Lambda(f)\) induced by
  any linear map \(f\) of \(L^*\); `gradeInv_eq_map`: \(\gamma=\Lambda(-1)\). Both are equalities
  of algebra homomorphisms out of the exterior algebra, checked on generators
  (`CliffordAlgebra.hom_ext`).
- `transposeMap_comp`: \(\Lambda(h_1^*)\Lambda(h_2^*)=\Lambda((h_2h_1)^*)\).
- `transposeMap_mul_extMul`: \(\Lambda(h^*)\varepsilon(\varphi)=\varepsilon(\varphi\circ h)
  \Lambda(h^*)\); `transposeMap_mul_contr`: \(\Lambda(h^*)\iota(hy)=\iota(y)\Lambda(h^*)\).
- `contr_mul_extMul_eq_transposeMap`: if \(\varphi(x)=1\), then
  \(\iota(x)\varepsilon(\varphi)=\Lambda(h^*)\) for \(h(y)=y-\varphi(y)x\). Both sides send
  \(\omega\) to \(\omega-\varphi\wedge\iota(x)\omega\): the left side by `contr_ι_mul`, the right
  side by induction on \(\omega\), since \(\psi\circ h=\psi-\psi(x)\varphi\) and
  \(\varphi\wedge\varphi=0\).

## Lie algebras

In the section `Lie`, \(\mathfrak g\) is a complex Lie algebra with a basis \((e_j)\).

- `contr_mul_extMul_basis`: \(\iota(e_z)\varepsilon(e^z)=\Lambda(h^*)\) for
  \(h(y)=y-e^z(y)e_z\).
- `basicProj_eq_transposeMap`: for a list \(zs\) of indices and a linear map \(Q\) with
  \(Q(e_j)=0\) for \(j\in zs\) and \(Q(e_j)=e_j\) otherwise,
  \(\prod_{z\in zs}\iota(e_z)\varepsilon(e^z)=\Lambda(Q^*)\). By induction on the list, using
  `contr_mul_extMul_basis` and `transposeMap_comp`.
- `contr_mul_basicProj`: \(\iota(e_z)\prod_{z'\in zs}\iota(e_{z'})\varepsilon(e^{z'})=0\) for
  \(z\in zs\), by `transposeMap_mul_contr` and \(Q(e_z)=0\).
- `lam_one`, `lam_ι_mul`: \(\lambda(x)1=0\) and
  \(\lambda(x)(\varphi\wedge\omega)=(-\varphi\circ\operatorname{ad}x)\wedge\omega+
  \varphi\wedge\lambda(x)\omega\), so \(\lambda(x)\) (`lam`) is the derivation of
  \(\Lambda\mathfrak g^*\) extending the coadjoint action. The second is `lam_mul_ext_sub`.
- `transposeMap_mul_lam`: \(\Lambda(h^*)\) commutes with \(\lambda(x)\) when \(h\) commutes
  with \(\operatorname{ad}x\), by induction on \(\omega\) with `lam_ι_mul`.
