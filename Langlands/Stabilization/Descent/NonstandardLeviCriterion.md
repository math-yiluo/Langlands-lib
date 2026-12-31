# A Cartan criterion for strict induction on Levi covers

`NonstandardLeviCriterionStatement` gives a criterion for applying the
strict induction of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VI.5.8, pp. 703–704, to the Levi covers of
VII.9.5, pp. 928–929. It uses the integer $N$ of vol. 1, III.6.1, p. 376,
in its component formulation.

For any nonstandard triple $U$ on $(C,D)$, `Bound.SameCartan U` says that
the simple Cartan matrices of the two groups agree under the given root
correspondence $\tau_U$. Then
$$
  N(U)=0 \quad\Longleftrightarrow\quad
  \langle \tau_U i,(\tau_U j)^\vee\rangle_C
  =\langle i,j^\vee\rangle_D
  \quad\text{for all simple }i,j.
$$

Suppose $T$ is a triple on $(A,B)$, the simply connected derived covers
of standard Levi subgroups of $C,D$ respectively. Use the based cover and
standard face data of `Bound.LeviFace`, and denote the root inclusions by
$X,Y$. The matching condition is
$$
   \tau_U(Yi)=X(\tau_T i)
   \qquad\text{for every simple root }i\text{ of }B.
$$
Then the two faces are proper simultaneously, and on each simple component
of $B$ there is a common positive rational ratio $b_U(Yi)/b_T(i)$. One has
$N(T)\le N(U)$. When the components of $D$ form a single Galois orbit,
$$
  N(T)<N(U)
  \quad\Longleftrightarrow\quad
  X\text{ is proper and }\neg\operatorname{SameCartan}(U).
$$
Properness here means that a simple root has nonzero value on the
cocharacter defining the face. The result applies to given triples and
covers. Existence of an induced triple is a separate question.
