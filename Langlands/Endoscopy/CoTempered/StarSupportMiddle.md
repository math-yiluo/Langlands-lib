# The grade exchanging two equal linear blocks

`StarSupportMiddleStatement` computes the middle term at the inducing rank in the geometric lemma calculation underlying AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem C.1.1, pp. 166–167. It identifies one actual graded representation, before passage to constituents.

Let $L$ and $P$ be successive table Levis of rank $n$, and write $P_L=M_L U_L$ for the upper parabolic. Assume the upper group is σ-compact, $P_L$ is closed with continuous projection and compact quotient, and each compact subset of $U_L$ is contained in a compact subgroup. The general linear group is a topological group. Choose an ordered double coset filtration for $P_L$ against itself and a representative $w$ in it.

`TableLevi.Middle` specifies the geometry used at this representative.

* $R=M_L\cap wP_Lw^{-1}$ has a decomposition with Levi $A$ and closed radical $N$, compact quotient in $M_L$, and the compact subgroup condition on $N$. Projection preserves $P_L\cap wP_Lw^{-1}$. Both $w$ and $w^{-1}$ carry $N$ into $U_L$, and the projection of $P_L\cap w^{-1}U_Lw$ lies in $N$.
* In the coordinates of $M_L$, $R$ is the product of the outer linear group with the lower parabolic. The radical is identified with the lower radical in the second factor. The second coordinate of $A$ factors through the lower Levi. Conjugation by $w^{-1}$ gives a topological automorphism $c$ of $A$ which, after projecting from $R$, gives exactly `P.middleProjection` in these coordinates.
* Write $\delta_D$ for the positive Haar scaling character of conjugation on a closed subgroup $D$. For $x\in R$, put $b=c(\operatorname{pr}_A x)$ and $X=U_L\cap wP_Lw^{-1}$. The required identity is
  $$\delta_{U_L}(x)\delta_{U_L}(b)\delta_N(b)=\delta_X(x)^2\delta_N(x).$$

For any smooth linear factor $Y$ and residual irreducible class $\tau$, the grade of `L.supportSeries` at this orbit is equivalent to the value of `P.middleFunctor L Y` on the normalized lower Jacquet module of the chosen model of $\tau$. This description requires neither cuspidality of $Y$ nor semisimplicity of the lower Jacquet module.
