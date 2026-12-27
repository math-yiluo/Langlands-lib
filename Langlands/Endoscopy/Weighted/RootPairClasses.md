# Rational classes on the exceptional coroot line

For an ordinary chart $A$ over $Z$, `A.corootClasses i` consists of the
rational classes whose index in the Galois coinvariants of the centralizer
cocharacters is the image of $m\alpha_i^\vee$ for some $m\in\mathbb Z$.
`index_distinguished` identifies the index of the distinguished class with
zero using the invariant at the origin. Linearity gives
`corootClass_eq_smul` for arbitrary multiples.

Suppose $M$ is closed under its reflections and stable under the given
finite group action. Let the exceptional pair of `ToralPoint.OnePair` be
$\{\alpha_i,-\alpha_i\}$ and suppose the descended square of the root
value in `RootSquare` is nonsquare in the base field. Some Galois element
moves the root value. The lifted correction for that element preserves
the pair and must interchange its members. By duality its inverse acts
on the corresponding cocharacter by negation (`neg_coroot_of_nonsquare`).
In coinvariants this kills twice the coroot class (`two_smul_corootClass`).

For a quasi-split group and $i\in M$, whenever twice the coroot class is
zero, `corootClasses_eq_pair` gives a rational class $c$ with index the
image of $\alpha_i^\vee$. Indeed this torsion element lifts to the coroot
span, so `ordinary_index` gives existence. By parity and injectivity the
whole set is $\{c_0,c\}$ with $c_0$ distinguished. For an induction from
$S$ into $M$ at a regular parameter represented by $Z$, if $i\notin S$
and the descended square is nonsquare, `RootInduction.classes_of_nonsquare`
proves $c\ne c_0$ by evaluating the weight at $c$ as $-1$.

These are derived steps for the ordinary class sums in Halleck-Dubé,
arXiv:2611.26750v1, (16.4.1), (16.4.3) and Lemmas 16.20–16.21,
pp. 158–160 for the lemmas. They do not assert that every class with
integral representatives lies on this line or evaluate any coset count.
