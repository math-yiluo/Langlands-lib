# Double-coset products at a compact open subgroup

The two multiplication lemmas in `Langlands.Hecke.HeckeAlgebra.Corner`
are internal consequences of the volume formula for double cosets in
`HarishChandraSchwartz.DoubleCosetMeasure` and the mass-one convolution
formula in `Hecke.DoubleCosetSandwich`. Write $T_g$ for the characteristic
function of $KgK$ divided by the Haar mass of $K$ and $q_g$ for the number
of left cosets of $K$ in $KgK$.

* `doubleCoset_mul_of_index_mul` proves $T_g T_h=T_{gh}$ if
  $q_{gh}=q_g q_h$. For subgroups $A,B,C$ equality in
  $[C:C\cap A]\le [B:B\cap A][C:C\cap B]$ with finite factors forces
  the injection of left cosets of $A$ represented in $B\cap C$ into those
  represented in $B$ to be surjective. Thus $B\subseteq(B\cap C)A$.
  Apply this with $A=hKh^{-1}$, $B=K$, $C=g^{-1}Kg$. This puts every
  $gkh$ with $k\in K$ in $KghK$. The mass-one convolution formula gives
  the identity after multiplication by the volume ratios.
* `doubleCoset_quadratic_of_subgroup` assumes $g\notin K$ and that
  $P=K\cup KgK$ is a subgroup. Then $T_g+1$ is the indicator of $P$
  divided by the mass of $K$. On the support of $T_g$, left translation
  leaves this indicator unchanged, so $T_g(T_g+1)=q_g(T_g+1)$ by integration.
  Expanding gives $T_g^2=(q_g-1)T_g+q_g$.
