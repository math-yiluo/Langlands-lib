# Auxiliary averages for presented classes

`descentPresented` proves `DescentPresentedStatement`. It applies the character test of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.7.9, pp. 899–900, to the averages in VII.7.1–2, pp. 872–873. Here $J$ denotes `Classes M`, the presented data modulo torus equivalence in a common diagram. The proof uses the injection $p$, the fibre description and `Edges.Tests` from `DescentCharacterFibreStatement`. The geometric identification with the full triples in $J(H)$ remains separate.

## Translating the fibre

Fix a class $j\in J$. The two edge values of $t\in P_0$ are trivial and each inertia restriction lies in the corresponding image subgroup. Thus $t p(j)$ satisfies the prescribed edge equations and inertia conditions. Choose a preimage $e(t)$ under $p$. Cancellation of $p(j)$ proves injectivity of $e$. For every $i\in J$, the quotient $p(i)/p(j)$ lies in $P_0$ by the same edge equations and closure of each inertia image under division. Injectivity of $p$ gives $e(p(i)/p(j))=i$. This proves $P_0\simeq J$ without any finiteness assumption.

## Detecting a nonzero average

Write $D$ for the finite set of rational representatives. At each supplied auxiliary level $W$, let $a(W,d,u)$ be the weighted transfer `summand` and put

$$\Phi(W)=\sum_{d\in D}\frac{1}{|U[W,d]|}\sum_{u\in U[W,d]}a(W,d,u).$$

If $D$ is empty, `DescentReductionStatement` gives $\Phi(W)=0$ without a base class. Otherwise `Inputs` supplies the exact diagram, openness, character and transfer comparisons, and duality data. Use `Edges.Tests` for the very same three maps $q_i$. It gives the implication

$$\chi_z\circ q_1=\omega_1,\quad \chi_z\circ q_2=\omega_2,\quad \chi_z\circ q_3=1
\quad\Longrightarrow\quad z\in p(J).$$

This is the range condition of `DescentReductionStatement`. Its surjectivity condition follows from the given multiplicative equivalence between parameters and continuous characters. The reduction then shows that $\Phi(W)\ne 0$ forces $\omega_I=\omega_H$ and supplies a class in $J$. Hence $J=\varnothing$ forces vanishing at every level for which the auxiliary data are supplied.

## First evaluation

Now assume $J$ finite and let $y_0$ be the image of the original test in the common quotient under $T_0$. For sufficiently large $W$ the formula is

$$\left(\sum_{j\in J}\delta_j\right)\!\cdot y_0
=\frac{|P_0|}{|D|}\cdot\Phi(W).$$

When $J$ is empty the empty sum and the vanishing just proved give the identity directly, without a finite enumeration of $P_0$. Otherwise transport finiteness to $P_0$ along the equivalence above. Apply `DescentEvaluationStatement` with this equivalence, the vanishing result, the given intermediate statements on germs, rows, limits, invariance and specialization, and the eventual comparison hypotheses for each pair $(d,u)$. Its second conclusion is the displayed identity. For empty $D$ this application uses the assumed vanishing of the sum of the $\delta_j$ and Lean's convention that division by zero is zero.
