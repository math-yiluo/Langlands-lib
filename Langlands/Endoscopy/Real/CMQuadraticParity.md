# Can both CM extensions be unramified at all finite places?

Write $E/K$ for a totally imaginary quadratic extension of a totally real number field. In `Langlands.Endoscopy.Real.Unitary` the answer for two consecutive base degrees is **no**, conditional on the explicit class field theory inputs below. This is an arithmetic test of the unitary application of the two globalizations in AGIKMS, Appendix E.3, pp. 197–199, especially (♭) on p. 198. Mok, Lemma 7.2.1 on p. 192, gives a lower bound on the number of real places. In the real case the lemma allows an extension unramified at every finite place. It does not prescribe the degree.

## The character and the conditional bridge

The quadratic character in Mok §2.1, p. 8, is represented here by `Langlands.ClassFieldTheory.Global.quadraticIdeleNormSign K E` on `IdeleGroup K`. It composes the class projection and arithmetic Artin map with the sign of the quadratic Galois group. Inversion does not change the sign. `omegaPrincipal` proves triviality on the diagonal $K^\times$ by writing a principal idèle as itself times the norm of one. `omegaArch` and `omegaFin` restrict the same character along the one-place inclusions. `Prime K` uses the height-one primes of the ring of integers.

`CMQuadraticCharacterStatement` is a theorem target, universal in such $K,E$. It asks for `CharacterLaws K E` with three clauses. These specify the class field inputs to the application and are not proved in this file.

* The kernel at a finite prime $v$ is the image on units of the algebra norm from $K_v\otimes_K E$ to $K_v$. Here units of a field means all its nonzero elements. For a split prime the norm on the product multiplies the two coordinates.
* Every prime above $v$ is unramified (`Algebra.IsUnramifiedAt` on rings of integers) if and only if that norm image contains $\mathcal O_v^\times$. This uses the subgroup of integral units. Triviality on $-1$ alone would be insufficient to characterize unramifiedness.
* For any idèle $x$ and finite set $S$ outside of which each finite local value on $x_v$ is one, evaluation on $x$ is the product over all infinite places times the product over $S$. This is the restricted product law, including the contribution of idèles with infinitely many nonidentity unit coordinates.

These clauses unpack the norm and local evaluation properties used with Mok's character. They are independent of transfer. `realCount` uses total reality to count `InfinitePlace K` by $[K:\mathbb Q]$. Every chosen extension of a real place is complex, hence ramified at infinity. By `quadraticIdeleNormSign_infinitePlaceIdele_neg_one` each contributes $-1$, giving `archProduct`. For `minusOneBridge`, take $S$ containing the ramified finite primes. The diagonal $-1$ has component $-1$ in each completion and lies in the integral unit subgroup at every finite place. The kernel and unit clauses give value one outside $S$. The product clause and `omegaPrincipal` now give

$$
 (-1)^{[K:\mathbb Q]}\prod_{v\in S}\omega_{E/K,v}(-1)=1.
$$

Consequently the finite product must equal $(-1)^{[K:\mathbb Q]}$ itself. For $S=\varnothing$, `evenDegree` uses the parity criterion for powers of $-1$ over $\mathbb C$. `cubicException` specializes to degree three and $S=\{v\}$, obtaining value $-1$ at $v$ and ruling out unramifiedness there by `evenDegree`. A Lean example checks both numerical sign equations for degrees two and three with empty and singleton finite sets. These checks neither construct fields nor give local spectral identities.

## The even-degree alternative

After cancellation, AGIKMS p. 199 uses exponents differing by one, the numbers of auxiliary real places. Replacing the base degrees by $d,d+2$ with $d\ge2$ even gives `EvenDegreeEquations`, namely

$$c b^{d-1}=c b^{d+1}=1.$$

`twoEvenSolutions` checks distinct solutions $(1,1)$ and $(-1,-1)$ in $\mathbb C^2$ by reducing both powers with their leading minus sign to the even power $(-1)^d$. The same ambiguity persists with any collection of even degrees. In contrast, given a single cancelled equation $c\prod_a b_a=1$, `normalizedAuxiliaries` substitutes the independently established equalities $b_a=1$. This gives $c=1$ with any finite set of auxiliary parameters. They may all differ. Neither calculation supplies the cancelled equation or the auxiliary normalization.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.3, Lemma E.3.1 and proof, pp. 197–199. `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* C. P. Mok, arXiv:1206.0882v5, §2.1 p. 8 before (2.1.3) and (2.1.5)–(2.1.6), §7.2 Lemma 7.2.1 p. 192. `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
