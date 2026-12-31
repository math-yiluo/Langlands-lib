# Integrating the approximation on the support rectangle

`sliceL1` projects the compact support to compact sets $A$ and $B$ and restricts the first measure to $A$ by pulling it back along the subtype inclusion. The restriction is finite. The continuous function on the rectangle gives a continuous family on $B$ of continuous functions on $A$, hence also of $L²$ classes.

Apply `CompactSlicesStatement` to this family. By induction on the linear span, `lift_family` realizes the resulting finite sum of products on the original spaces using slices at the same points. The lemma `properties` shows that the new function is continuous and vanishes outside $A \times B$, since each slice product has these properties.

For each $y$ in $B$, the error integral over $X$ reduces to the integral on the subtype $A$. The finite-measure estimate `norm_bound` bounds it by $C$ times the uniform $L²$ error, with $C$ the square root of the measure of $A$. Outside $B$ the integral vanishes. Fubini now gives the desired bound, since the uniform tolerance used on the rectangle is $ε/(ν(B) C+1)$. The extra unit allows either measure of a projection to be zero.
