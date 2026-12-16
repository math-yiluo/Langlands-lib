# Components of fixed complex diagonalizable groups

Let a group $\Gamma$ act on a finitely generated abelian group $M$ by the integral representation $\rho$. The complex points of the diagonalizable group with character module $M$ are $\operatorname{Hom}(M,\mathbf C^\times)$. In Lean the source of a multiplicative homomorphism is `Multiplicative M`. A point belongs to `fixedDual ρ` precisely when its value on $\rho(\sigma)x$ equals its value on $x$ for every $\sigma$ and $x$. This expresses invariance under the contragredient action.

`coordinates` gives this subgroup the topology induced by evaluation on all of $M$. For a finite generating set this is also the topology induced by evaluation on those generators, since every other coordinate is a product of integral powers. `Components ρ` is the quotient by the connected component of the identity for that topology. `component` is the quotient homomorphism.

Every fixed point factors through $M_\Gamma$ by the universal property of coinvariants. `onCoinvariants` constructs this factor and `torsionRestriction` restricts it to `TorsionCoinvariants ρ`, the integral torsion submodule of $M_\Gamma$. `ComponentDualityStatement` asserts that the torsion subgroup and the component group are finite and that there is an isomorphism

$$
\pi_0\big(\operatorname{Hom}(M,\mathbf C^\times)^\Gamma\big)
\simeq \operatorname{Hom}\big((M_\Gamma)_{\mathrm{tors}},\mathbf C^\times\big)
$$

whose composite with `component` is `torsionRestriction`. This equation specifies the isomorphism on every representative. The module states this result and constructs the maps preceding the isomorphism.

## Mathematical origin

Kottwitz, *Stable trace formula, cuspidal tempered terms*, Lemma 2.2, pp. 616–617, computes components of the fixed diagonalizable group using an exponential sequence. See also (3.3.1), p. 621, for the local torus application. The source is `kottwitz-1984-cuspidal-tempered-terms`, SHA-256 `d455f209214e1ffe160042d45456a441edced95587468b4dab118a81e10e3856`.

The displayed statement is a derived description. The fixed group is the complex dual of $M_\Gamma$. Splitting this finitely generated abelian quotient into its finite torsion and a free summand exhibits restriction to torsion as surjective with connected kernel, a product of copies of $\mathbf C^\times$. Its finite target is discrete in evaluation coordinates. This calculation uses only the abstract action, so the statement permits arbitrary groups and actions. It does not require that $M$ itself be free.

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.6.1–1.6.4, pp. 15–16, one uses the cocharacter lattice for the dual torus and the character module of the dual centre for the reductive comparison. The source is `ngo-2010-fundamental-lemma-published`, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`. This calculation concerns the component side of those dualities. Identifying Galois cohomology with the corresponding torsion group is a separate arithmetic result.
