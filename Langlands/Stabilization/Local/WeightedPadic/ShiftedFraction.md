# Translating the parameter in the Laurent identity

An imaginary twist $t$ multiplies the complex unramified character $z$ by the
unitary character $u_t$. Translation by $u_t$ sends interior points of a set
into the interior of its translated image. The proof pulls a neighborhood
back under the continuous translation by $u_t^{-1}$.

Multiply each coefficient of a Laurent series at $x$ by the nonzero phase
$u_t(x)$. This preserves support and turns evaluation at $z$ into evaluation
of the old series at $zu_t$. Apply the operation to numerator and denominator
of the first fraction $A$, giving a translated fraction $D$.

`IntertwinerFraction.compare_translated` starts from a comparison on a
neighborhood of a point where the second denominator is nonzero, conditional
on the nonvanishing of both relevant denominators. The point witnessing
nonvanishing for the first denominator can be translated by $u_t^{-1}$ to
witness the same fact for $D$. By `ComplexTwist.exists_nearby` there is a
point in the neighborhood where both denominators are nonzero. Continuity
keeps them nonzero in a smaller neighborhood. `compare_values` then applies
the Laurent identity to the comparison, with its two coordinate maps and
constant scalar. Specializing to $z=u_s$ and using $u_su_t=u_{s+t}$ proves
the comparison whenever $s+t$ and $s$ are regular for the respective
fractions.
