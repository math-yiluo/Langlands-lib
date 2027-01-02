# The triple on the derived covers of matching Levi subgroups

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.9.3, pp. 925–926, pass from a nonstandard triple to the simply connected
derived covers of corresponding Levi subgroups. VII.9.5, pp. 928–929, uses
this construction to apply induction before descending the unipotent
distributions. `NonstandardRestrictionStatement` isolates the construction
and the application of induction. The bounds concern the integer of vol. 1,
III.6.1, p. 376, ordered as in vol. 2, VI.5.8, pp. 703–704.

Fix a characteristic zero field, an ambient triple $U$ on $(C,D)$, and two
`LeviFace` data $X,Y$ with simply connected covers $A,B$ of the derived
groups. The data include the standard faces, covers and compatible bases.
Write $x,y$ for the composite maps on signed root indices from the covers
to the ambient groups, and $p_X,p_Y$ for the corresponding maps of rational
cocharacter spaces (`ambientPush`). A `Restriction` is a triple $T$ on
$(A,B)$ such that

$$
p_Y j_{T,*}=j_{U,*}p_X,\qquad
x(\tau_T i)=\tau_U(y(i)),\qquad b_T(i)=b_U(y(i))
$$

for every signed root index $i$ of $B$. In `Corresponding`, the roots of the
second Levi are precisely the inverse image under $\tau_U$ of the roots of
the first Levi.

* The two faces correspond if and only if there is a unique restriction.
  For any triple $L$ on their Levi groups restricting $U$ in the sense of
  `LeviTriple.Restricts`, the restrictions are exactly the triples induced
  by $L$ on the covers in the sense of `CoverIsogeny.Induced`.
* Every restriction implies correspondence and matching on simple roots.
  Properness is equivalent on the two sides and $N(T)\leq N(U)$. If the
  simple components of $D$ form one Galois orbit, strict inequality is
  equivalent to $X$ being proper and the two ambient Cartan matrices
  differing under $\tau_U$. Properness means that some simple root has
  nonzero value on the defining cocharacter.
* Over a number field take corresponding faces, one orbit as above, a
  proper first face and differing ambient Cartan matrices. Given a family
  `M` of presentations with `M.Below (inductionBound U)`, there is a
  restriction of strictly smaller cost for which the chosen presentation
  satisfies `Comparison.Correspond` at every good set of places.

Uniqueness refers to the given faces and covers, including the specified
root indices and factors. The last conclusion is on the covers. The passage
back to the Levi groups with the modified Tamagawa factors requires the
additional distribution identities of VII.9.5.
