# The two radical determinants in parabolic descent

These are geometric inputs for the orbital equality in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 p. 34 and
I.3.1 pp. 56–57 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
See [ParabolicIntegral](ParabolicIntegral.md) for the normalization of the
test integral and the convention issue on p. 56.

`LeviCoordinates` takes a represented parabolic $P\subset G$, a rational
Levi $M$ and its [geometric unipotent radical](../../GroupScheme/Rational/LeviSubgroup.md)
$U$ with multiplication $M\times U\simeq P$. In the rational charts the
inclusion of twisted spaces is $j(y)=i(y)z$, with $i$ the inclusion of
rational Levi points and $z$ the ambient coordinate of the Levi origin.
The scheme action $\operatorname{Int}(z)\circ\alpha$ restricts to $\beta$
on $M$. For every $y\in M(F)$ the action at $j(y)$ restricts on $U$ to
the specified scheme automorphism. This ties the analytic chart to the
actual groups and to the algebraic adjoint differential. `regular` takes
points strongly regular both in the Levi and in the ambient twisted space,
as defined in [Source](Source.md). The determinant statements use `Toral`,
which asks for semisimple models with neutral centralizers tori on both
sides. This also allows projection from a central extension without
requiring commutativity of the full projected centralizer.

Let $A_y$ denote the differential on $\mathfrak u$ of the automorphism
at $j(y)$. Use the residue-normalized absolute value on $F$ and set

$$
 \delta(y)=|\det A_y|_F,\qquad a(y)=|\det(1-A_y^{-1})|_F.
$$

These are `modulus` and `jac`, respectively. Both use the entire Lie
algebra of $U$. In local characteristic zero `LeviJacobianStatement`
asks for the square of the analytic root to be $\delta$ everywhere, and
for the commutator measure identity with scalar $a(y)$ on each orbit in
the comparison domain, including positivity and constancy of the root
along that orbit. A route is to use the descending central series of the
unipotent group. The commutator in the analytic chart has linear part
$1-A_y^{-1}$ on the associated graded. A nonzero fixed tangent vector
in $\mathfrak u$ would give a unipotent direction inside the neutral
centralizer torus.

`LeviDiscriminantStatement` asks for the identity

$$
 D^{\widetilde G}(j(y))^{1/2}=D^{\widetilde M}(y)^{1/2}\delta(y)^{1/2}a(y).
$$

Its origin is the pairing of the two opposite radical Lie algebras. Their
expected extra factors in the moving determinant are $|\det(1-A_y)|_F$
and $|\det(1-A_y^{-1})|_F$. The former equals $\delta(y)a(y)$, giving
the displayed product after taking square roots. The two statements
isolate the measure and Lie algebra calculations separately. The data
assume existence of compatible algebraic and topological coordinates.
