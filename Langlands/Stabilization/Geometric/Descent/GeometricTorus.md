# Recognizing semisimple points by geometric tori

Let $C$ be a component over a field $F$ of characteristic zero.
`Component.InGeometricTorus` means that the image of a rational point
over $K=\overline F$ belongs to a closed torus in $C_K$.
`Component.semisimple_iff_inGeometricTorus` identifies this condition with
geometric semisimplicity of the matrices in every representation over $F$.
This form of the criterion allows one to study lifts of the semisimple
classes indexing Arthur, *A stable trace formula II*, §1, (1.4).

Here is the step that permits representations defined over $K$.
Suppose a closed embedding into a general linear group over $K$ sends
$x$ to a semisimple matrix $M$. Write $P_w$ for its spectral idempotents.
In the exponential polynomial algebra of `GroupScheme.JordanComponents`,
form $\Phi=\sum_w [w]P_w$, where $[w]$ denotes the group algebra element
of $w\in K^\times$. Orthogonality gives an inverse by replacing $[w]$
with $[w^{-1}]$. Evaluation at $(a,b)$ gives $M^a$ independently of $b$,
for every natural number $a$.

By `exists_expPoly_point` the matrix comes from a point of the group,
since its evaluations at $(a,a)$ come from $x^a$. Injectivity of the
embedding shows that the evaluations at $(a,0)$ also equal $x^a$.
Applying any representation now expresses the powers of its matrix at
$x$ as evaluations at $(a,0)$. The exponential polynomial criterion
`isSemisimple_of_expEval_pow` proves semisimplicity of that matrix.
This proves `semisimple_of_closed_matrix`.

Apply this argument to the scalar extension of a closed embedding over
$F$. The maximal torus theorem over $K$ now gives the required torus.
Conversely, the restricted representation on a torus has semisimple
matrices by the multiplicative type criterion. The proof descends that
criterion from an algebraic closure of $K$ to $K$ using scalar extension
of endomorphisms. Naturality of matrices of extended points then gives
the original test over $F$.
