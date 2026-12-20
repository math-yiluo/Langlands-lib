# Rational multiplicity in a singular adelic class

Let $G$ be connected reductive over a number field $F$ in `Type 0`. Let $i:I\to G$ represent the **full** centralizer of a section $x\in G(F)$ and assume $I$ is connected reductive. Let $d:D\to G$ be the derived subgroup with $D$ simply connected, and let $q:G\to T$ be its fppf quotient, with $T$ a torus. Thus $T$ plays the role of the group called $D$ on p. 394 of Kottwitz (1986).

Write $K_J=\ker^1(F,J)$ for the pointed set of everywhere locally trivial torsor classes (`NumberFieldHasseKernel`) and $A_J=\ker^1(F,Z(\widehat J))$ for `DualCentreSha`, computed on the dual centre in integral character coordinates. For $f:J\to L$ write $f_*$ for the map on $K$ and $f^*$ for `dualCentreShaMap` from $A_L$ to $A_J$. Characters are `AddChar` with complex values, so the distinguished character is constantly $1$.

## External input

`TorusTargetHasseDuality` specifies the part of Kottwitz (1984), §4.2, needed here. For $J=G,I,T$ the groups $A_J$ are finite and the supplied bijections $e_J:K_J\simeq A_J^\vee$ are pointed. For $f=q$ and $f=q\circ i$ only, we require
$$
 e_T(f_* a)(b)=e_J(a)(f^* b).
$$
Both maps have normal image since the target is commutative. The source uses the negatives of the Sansuc bijections so the torus case is Tate–Nakayama, (4.2.4). The statement works for any pointed bijections satisfying these two equations, without requiring a sign convention beyond their mutual compatibility. The source invokes the no-$E_8$ hypothesis for this external input. The conditional statement does not assert existence of the bijections. In the semisimple application, connectedness of the full centralizer and applicability of this duality are needed separately. No regularity hypothesis is used in the count.

## Conclusion

`CentralizerCountStatement` asserts $e_G(i_*a)(b)=e_I(a)(i^*b)$, now for the possibly nonnormal inclusion, and a bijection of the fibre of $i_*$ at the distinguished point with the complex characters of $C=A_I/i^* A_G$. Both the fibre and `AdelicallyConjugateClasses x` are finite and
$$
 \#\{G(F)\text{-classes in the geometric class of }x\text{ adelically conjugate to }x\}
 = \#\ker(K_I\to K_G) = \# C.
$$
This is the rational-centralizer form of (9.6.2)–(9.6.3). The passage from $I$ to the inner form $I_0$ and the comparison of Tamagawa numbers are separate.

## Sources

* Kottwitz, *Stable trace formula, cuspidal tempered terms* (1984), `kottwitz-1984-cuspidal-tempered-terms`, §§4.1–4.2, (4.2.2)–(4.2.4) and Lemma 4.3.1, p. 623. The duality and normal functoriality there supply the external hypothesis.
* Kottwitz, *Stable trace formula. Elliptic singular terms* (1986), `kottwitz-1986-elliptic-singular-terms`, §4.2, p. 378, and §9.6, (9.6.2), the intervening square and (9.6.3), p. 394. The formulation isolates the square and count before inner twisting and records the character bijection giving the second equality.
