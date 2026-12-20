# Transport of Cartan points and coroot factors

The normalizer action gives `simple_translate` on regular Cartan points. Conjugating
each coroot factor along a word and using the inversion set recursion gives
`correction_step` for right extension.

For the right action in `IsCartanTranslate`, a point $z'$ over $w$ has
coordinate homomorphism $z.x\circ\mathrm{toralAction}(w)$. Evaluating this
on a linear character function gives `translated_value`, namely
$i(z')=(wi)(z)$ for every root $i$. The tangent of a split torus is
determined by these coordinate data on characters. Hence `vector_eq` gives
equality of ambient vectors from equality of coordinate homomorphisms.

For a simple reflection the new tangent is obtained by applying the
differential of the inverse torus reflection. The formula for the reflected
character proves compatibility with the required coordinates, and the
permutation of roots proves regularity. The normalizer action on toral
vectors identifies this vector with the image under the inverse of the
simple representative. The extra torus factor fixes the original vector,
so the corrected representative carries the new vector to the original.

On cocharacters, composition with the torus reflection sends $i^\vee$ to
$(s_ai)^\vee$ by the root datum pairing. Using this identity and list
induction moves the coroot point for $a$ left through the product of
representatives of $L$. For $w$ the product of $L$, its parameter becomes
$(wa)(z)$ by the coordinate identity above, and the coroot is now
$(wa)^\vee$. If $wa$ is positive, `roots_step` identifies this extra factor
with the unique new term of the finite torus product for $ws_a$. This proves
the right extension formula in the order used by `KostantRootMaps.correction`.
