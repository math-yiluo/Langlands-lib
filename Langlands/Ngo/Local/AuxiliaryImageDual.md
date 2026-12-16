# The auxiliary image and its diagonalizable dual

This is the lattice part of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §3.9, Proposition 3.9.2 and its proof, pp. 50–53. It uses the
pointed monodromy convention of §3.7, p. 47. The auxiliary datum is the
one obtained by embedding the centre into the original maximal torus,
as described in `Langlands.Endoscopy.ConnectedCentreDatum`.

Let $D$ be a finite reduced based root datum, $Y$ its cocharacter lattice,
$Y_1$ the auxiliary lattice, and $w:I\to W$ a Weyl-valued homomorphism.
Use the left actions through inverse coweight equivalences. Write
$B_w=\operatorname{im}(Y_I\to (Y_1)_I)$ and $q_w:Y\to B_w$ for the
surjective projection. These are `auxiliaryImage` and `auxiliaryProjection`.
`AuxiliaryImageDualStatement` has the following conclusions.

* The dual of $q_w$ is a closed immersion of diagonalizable group schemes
  over any commutative base ring. Over an algebraically closed field, a
  character $\kappa$ of $Y$ with values in the multiplicative group factors
  uniquely through $q_w$ exactly when $w(I)$ lies in the subgroup generated
  by reflections with $\kappa(\alpha^\vee)=1$. Here `dualRootWeyl` is
  defined by those reflections. Its identification with the Weyl group of
  the connected dual centralizer is a separate result.
  The containment uses the inertia image as in the proof on p. 53, correcting
  the component group $\pi_0(\mathcal P_v(J_a^0))$ printed on p. 50
  in place of the subgroup $\pi_a^\bullet(I_v)$.
* Suppose $w'(\delta i)=a w(i) a^{-1}$ with $a$ a datum automorphism and
  $\delta$ an automorphism of $I$. There is a unique additive equivalence
  $e:B_{w'}\to B_w$ with $e q_{w'}=q_w a^*$ and the corresponding
  commutative square on diagonalizable groups over every base ring.
  Here $a^*$ denotes the contravariant coweight map.
* When $w$ comes from a chosen algebra point $x$ whose free Weyl orbit
  contains its Galois translates, replacing $x$ by $x\circ\rho(u)$ gives
  this identification for $a=u^{-1}$, with the new point satisfying the
  same orbit condition.
* For $S$ normal in $G$, take $I=S$ and suppose $a:G\to\operatorname{Aut}(D)$
  restricts to $w$ on $S$. There is a unique action of $G/S$ on $B_w$
  satisfying $[g]q_w(y)=q_w((a(g)^{-1})^*y)$ and the corresponding
  identities on diagonalizable groups. This allows an arithmetic action
  on the datum outside the Weyl group.

The group $I$ and its action are inputs. The identification of $B_w$
with geometric Picard components and the construction of the cameral
fibre of a local invariant are separate from this statement.
