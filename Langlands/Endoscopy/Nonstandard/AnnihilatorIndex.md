# Annihilator indices in Waldspurger §6.3

The first index on the right of (20) belongs to the annihilator of $S_2$ and occurs **inverted**. The corrected first equality on p. 171 is therefore

$$
 c_I(s',\bar L)c_J(s',\bar L)^{-1}=[S_2:S_1]=[S_1:S_2]^{-1}.
$$

This module states the character calculation after the two groups have been identified. The identification of the endoscopic centres and the later passage to (21) are separate. The four statements below are targets, with no proofs supplied here.

## The groups in (20)

Let $X$ be a finite free abelian group. `TorusPoints X` writes $\operatorname{Hom}(X,\mathbb C^\times)$ using `Multiplicative X` for the domain. For a sublattice $S$, `latticeAnnihilator S` uses [characterAnnihilator](../../Group/CharacterAnnihilator.md) to form the subgroup

$$
 K(S)=\{t\mid t(x)=1\text{ for every }x\in S\}.
$$

On p. 170 take $U=Z_{\widehat M'_\epsilon}^{\Gamma_F,0}$ and $X=X^*(U)$. In the paper's notation this is the quotient of $Y_*$ by $((1-\Gamma_F)(Y_{*,\mathbb Q})+R^1_{\mathbb Q})\cap Y_*$. The images of $R_1$ and $j_*^{-1}(R_2)$ in $X$ are $S_1$ and $S_2$, respectively, with $j_*$ directed from 1 to 2. These images differ in construction from the full invariant coroot lattices of [LatticeCoefficient](LatticeCoefficient.md).

Write $K_i=K(S_i)$. The last paragraph of p. 170 gives the following dictionary on complex points.

| Position in (20) | Group | Lean expression |
| --- | --- | --- |
| First numerator, in the inverse factor | $\widehat\tau_{ad}^{-1}(Z_{\widehat{\bar L}_{ad}[\bar s']}^{\Gamma_F})\cap U$ | `latticeAnnihilator S₂` |
| Second numerator | $Z_{\widehat L^\epsilon}^{\Gamma_F}\cap U$ | `latticeAnnihilator S₁` |
| Common denominator | $Z_{\widehat L^\epsilon}^{\Gamma_F,0}$ | `D` |

`AnnihilatorIndexStatement X` assumes $S_1,S_2$ commensurable and allows **any** $D$ contained in both $K_i$ with finite index in each. Set $i_k=[K_k:D]$, written `D.relIndex (latticeAnnihilator Sₖ)` and cast to $\mathbb Q$. Its conclusion `annihilatorIndexFormula S₁ S₂ D` gives the three successive equalities

$$
 i_2^{-1}i_1=\frac{i_1}{i_2}
 =\operatorname{relativeIndex}(S_2,S_1)
 =\operatorname{relativeIndex}(S_1,S_2)^{-1}.
$$

## Why the order reverses

`AnnihilatorQuotientStatement X` takes $A\le B\le X$ with $[B:A]$ finite. It asks for $K(B)\le K(A)$ of finite index, a group isomorphism

$$
 K(A)/K(B)\simeq\operatorname{Hom}(B/A,\mathbb C^\times),\qquad
 [t]\longmapsto([b]\mapsto t(b)),
$$

and equality of the subgroup index with the cardinality of this character group and hence with $[B:A]$. Here `A.addSubgroupOf B` realizes $A$ inside $B$, and `subgroupOf` does the same for the annihilators. The evaluation clause fixes the restriction map. Indeed a character of $B/A$ pulls back to $B$ and extends to $X$ by divisibility of $\mathbb C^\times$. The kernel of restriction is $K(B)$. A finite abelian group has as many complex characters as elements, as one sees on cyclic factors by counting roots of unity.

For the application put $I=S_1\cap S_2$. The two indices $[K(I):K_i]$ are $[S_i:I]$. Multiplying each by the corresponding $[K_i:D]$ gives the same $[K(I):D]$, whence $i_1/i_2=[S_2:I]/[S_1:I]$. This is exactly the published convention for `relativeIndex S₂ S₁`. No containment between the $S_i$ is needed.

`latticeSaturation S` consists of $x$ with $nx\in S$ for some positive integer $n$. `AnnihilatorSaturationStatement X` asks that commensurable $S_i$ have the same saturation $T$, each contained in $T$ with finite index, and that $D=K(T)$ satisfy both inclusions, both finiteness conditions,

$$
 [K_i:D]=[T:S_i]\quad(i=1,2),
$$

and the same index formula. Commensurability gives equality of saturations by clearing multiples through $I$. The group $T/S_i$ is the torsion subgroup of the finitely generated group $X/S_i$, so the finite quotient calculation applies. This specialization does not require a geometric description of $D$.

## Rank one

`AnnihilatorIndexIntStatement` uses $X=\mathbb Z$, $S_1=2\mathbb Z$, $S_2=3\mathbb Z$. Their intersection is $6\mathbb Z$, of indices $3$ and $2$, and both saturations equal $X$. Evaluation at $1$ identifies $K_1,K_2$ with the second and third roots of unity. Thus $D=K(X)$ is trivial and the two annihilator indices are $2$ and $3$. The target includes commensurability, these saturations, the triviality of $D$, both subgroup indices, the formula and both values $[S_1:S_2]=3/2$, $[S_2:S_1]=2/3$.

The following conditional application shows how the three general statements fit together. It uses `Mathlib.Data.ZMod.QuotientGroup` and `Mathlib.Tactic.NormNum` in the module's namespace.

```lean
open AddSubgroup

example (q : AnnihilatorQuotientStatement ℤ) (s : AnnihilatorSaturationStatement ℤ)
    (i : AnnihilatorIndexStatement ℤ) :
    let A := zmultiples (2 : ℤ)
    let B := zmultiples (3 : ℤ)
    let D := latticeAnnihilator (latticeSaturation A)
    annihilatorIndexFormula A B D ∧
    relativeIndex B A = 2 / 3 ∧ relativeIndex A B = 3 / 2 := by
  intro A B D
  have hA : A.relIndex B = 2 := by simpa using Int.relIndex_zmultiples_mul 2 3
  have hB : B.relIndex A = 3 := by simpa using Int.relIndex_zmultiples_mul 3 2
  have h : A.Commensurable B := ⟨⟨by rw [hA]; decide⟩, ⟨by rw [hB]; decide⟩⟩
  obtain ⟨_, a, b, fa, fb, _⟩ := s A B h
  obtain ⟨da, fda, _⟩ := q A (latticeSaturation A) a fa
  obtain ⟨db, fdb, _⟩ := q B (latticeSaturation A) b fb
  refine ⟨i A B h D da db fda fdb, ?_⟩
  norm_num [relativeIndex, hA, hB]
```

## Sources

* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §6.3, p. 170 (20) and the paragraphs following it through the first display on p. 171. `waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.
* J.-L. Waldspurger, *Errata*, 3 November 2009, §1, p. 1, second display correcting p. 171. `waldspurger-2009-errata-pondere-tordu`, SHA-256 `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`, also the file `Waldspurger--Errata on transfer factors and twisted endoscopy--2009.pdf` in `waldspurger-2009-errata-twisted-weighted-fl`.

The general common subgroup, quotient and saturation formulations make explicit the elementary character argument underlying the correction. The integer example tests its orientation independently of the endoscopic setting.
