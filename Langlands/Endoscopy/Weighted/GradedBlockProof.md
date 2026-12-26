# Proof of the projection of radical Haar measure and commutators to a graded block

`gradedBlock` proves [`GradedBlockStatement`](GradedBlock.md). It applies
`gradedBlock_of_gradedLaw`, which derives the statement from
[`GradedLawStatement`](GradedLaw.md), to the proof `gradedLaw` of that
statement in [GradedLawProof](GradedLawProof.md). Only the filtration for the multiplication is used from
`GradedLawStatement`, and only for the absolute continuity.

Notation follows [GradedBlock](GradedBlock.md): $q$ is `D.proj`, $E$ is
`D.E`, $π=E^{-1}\circ q$ is `D.logProj`, $p$ is `D.law.mul`, $D_z$ is
`dilate D.law.w z` and $L$ is `D.law.L`.

## Identities of the chart

These lemmas hold for any `GradedBlock` over a field with a topology.

- `GradedBlock.E_zero`: $E(0)=1$. The axiom `GradedLaw.left` at $x=0$
  gives $p(0,0)=0$, so $E(0)=E(p(0,0))=E(0)E(0)$.
- `GradedBlock.proj_eq_E_logProj`: $q(u)=E(π(u))$.
- `GradedBlock.proj_mul_inv_E_logProj`: $q\bigl(u\,E(π(u))^{-1}\bigr)=1$,
  because $q$ is a homomorphism equal to the identity on $H$. So
  $u=k\,E(π(u))$ with $k$ in the kernel of $q$.
- `GradedBlock.logProj_E_mul`: $π(E(x)u)=p(x,π(u))$. Indeed
  $q(E(x)u)=E(x)\,q(u)=E(x)E(π(u))=E(p(x,π(u)))$.

## The commutator

`GradedLaw.A_eval_mulVec` computes the specialized polynomial matrix,
$A(t)x=D_{1+t}(Lx)$: the $(i,j)$ entry of $A(t)$ is $(1+t)^{w_i}L_{ij}$.
At $t=z-1$, `GradedLaw.Δ_sub_one` gives
$Δ_{z-1}(x)=p(-D_zLx,\,x)$, by the definition of the displacement.

`GradedBlock.logProj_action` takes an automorphism $a$ with `D.Action a z`
and $u\in U$. Put $y=π(u)$ and $k=u\,E(y)^{-1}$, so that $q(k)=1$ and
$u=k\,E(y)$. Since $a$ preserves the kernel of $q$,
$$
q(a(u))=q(a(k))\,q(a(E(y)))=E(D_zLy).
$$
Hence
$q(a(u^{-1})u)=q(a(u))^{-1}q(u)=E(-D_zLy)\,E(y)=E(p(-D_zLy,\,y))$, using
the axioms `neg` and `mul` of the chart. Applying $E^{-1}$ gives
$π(a(u^{-1})u)=p(-D_zLy,\,y)$, which is $Δ_{z-1}(y)$ by
`GradedLaw.Δ_sub_one`.

## The inverse orbit of a fixed vector

`GradedBlock.orbit_logProj` takes a representation $ρ$, a vector $v$ fixed
by the kernel of $q$, and a function $f$ with $f(x)=ρ(E(x)^{-1})v$ for all
$x$. With $y$ and $k$ as above, $u^{-1}=E(y)^{-1}k^{-1}$ and
$q(k^{-1})=1$, so
$ρ(u^{-1})v=ρ(E(y)^{-1})\,ρ(k^{-1})v=ρ(E(y)^{-1})v=f(y)$.
The statement applies this to the evaluations of the polynomial vector.
For the constant terms, `GradedBlock.E_zero` gives
$f(0)=ρ(1)v=v\neq 0$, so some coordinate polynomial has nonzero value at
$0$.

## Absolute continuity

Let $μ$ be the product measure $ν^{\otimes n}$ on $F^n$. The field $F$ is
second countable
(`Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology`),
so the Borel and product structures on $F^n$ and on $F^n\times U$ agree,
$μ$ is an additive Haar measure and $ν$ and $μ$ are σ-finite. The field is
infinite (`Langlands.LocalField.infinite_of_isNonarchimedeanLocalField`), so
`GradedLawStatement` applies to `D.law`. It gives subspaces
$F^n=W_0\supseteq\cdots\supseteq W_m=0$ with
$p(x+s,y+r)-p(x,y)-(s+r)\in W_{i+1}$ for $s,r\in W_i$.

1. *Right multiplication preserves $μ$.* For fixed $y$, taking $r=0$ shows
   that $x\mapsto p(x,y)$ is triangular with identity linear part. It is
   continuous, since its coordinates are polynomials
   (`MvPolynomial.continuous_eval`). By
   `Langlands.Endoscopy.Weighted.UnipotentBijection.measurePreserving_of_triangular`
   it preserves $μ$.
2. *Measurability.* $π$ is continuous, hence measurable.
3. *Null sets.* Let $Z\subseteq F^n$ be measurable with $μ(Z)=0$, and put
   $S=π^{-1}(Z)$ and $T=\{(x,u)\in F^n\times U : E(x)u\in S\}$, a
   measurable set. Its product measure is computed in two orders.
   - By `Measure.prod_apply`, the section of $T$ at $x$ is the preimage of
     $S$ under left multiplication by $E(x)$. Left invariance of $du$
     (`measure_preimage_mul`) gives $(μ\otimes du)(T)=du(S)\,μ(F^n)$.
   - By `Measure.prod_apply_symm`, the section of $T$ at $u$ is
     $\{x : p(x,π(u))\in Z\}$ by `GradedBlock.logProj_E_mul`. By step 1
     it has measure $μ(Z)=0$, so $(μ\otimes du)(T)=0$.

   Since $μ\neq 0$, $μ(F^n)\neq 0$, hence $du(S)=0$. Thus
   $π_*du\ll μ$, which with step 2 is the quasi-measure-preservation in the
   statement. This is the Fubini argument of
   [GradedBlock](GradedBlock.md), with the product measure of a single set
   computed in both orders. No normalization of Haar measures is used.
