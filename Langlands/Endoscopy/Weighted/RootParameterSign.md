# The product on an opposite pair of embeddings

For the symmetric root representatives of Mœglin–Waldspurger I.2.2,
p. 30, the product of the two coordinates of the induced parameter
detects an inversion. The result uses `Signed.Quadratic`, which specifies
the reciprocity isomorphism for the root field, a homomorphism from the
pair stabilizer to the fixed field units, the quadratic norm criterion,
and compatibility with transfer written with representatives $1,w_0$.
These are arithmetic inputs. The character on the root field is required
to have the relative norm subgroup as the kernel of its restriction to
the fixed field.

Write $v=v_i(w)$ for the step at a positive embedding. If the inverse
image of $i$ stays positive, the product of the two steps is
$v w_0 v w_0^{-1}$. This is the transfer word of $v$, whose fixed field
value is a norm. If the inverse image is negative, the product is
$(v w_0)^2$. This is the transfer word of $v w_0$, which exchanges the
two embeddings and hence gives a non-norm. These identities follow by
substituting the signed coset representatives. The character on a
non-norm in the fixed field is $-1$, since its square is one by the
norm of the same unit. `opposite_product` therefore gives $1$ in the
first case and $-1$ in the second. `eval_artin` also recovers the
original character from its pullback to the stabilizer.
