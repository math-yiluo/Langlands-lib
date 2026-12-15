# The power map at diagonal reduction level

For a nonarchimedean local field $F$, let $I$ be the inverse image of the diagonal subgroup under reduction of $\mathrm{GL}_{r+1}(\mathcal O_F)$. For a tuple $a$ of nonzero entries, `kpRegularCell a` is $I\operatorname{diag}(a)I$. This is the untwisted double coset used in `BaseChange.RegularElementaryDoubleCoset`, expressed directly with field elements so that the tuple and its powers can be treated together.

Suppose the multiplicative valuations of $a$ are strictly increasing. Then `mem_kpRegularCell_iff` describes this set as the $I$-conjugates of the diagonals with the same ordered valuations. To prove this, conjugate a double coset representative to $\operatorname{diag}(a)w$ with $w\in I$. Write $w$ as an integral diagonal times a first principal congruence element. The integral diagonal does not change the valuations. Apply `kp_exists_diagonal_of_mem_principal_ray` to this principal double coset. Conversely the coordinatewise ratio to $a$ gives an integral diagonal and hence belongs to $I$. Distinct valuations give regular semisimplicity by `kpRegularCell_regular`.

For every positive integer $n$, `pow_mem_kpRegularCell_iff` proves
$$x^n \in I\operatorname{diag}(a^n)I \quad\Longleftrightarrow\quad x\in I\operatorname{diag}(a)I.$$
Indeed, conjugate $x^n$ to a diagonal with the prescribed valuations. In those coordinates $x$ belongs to the centralizer of the diagonal, which is the singleton Levi by `kp_glCentralizer_diagonalUnits`. Thus $x$ is diagonal there too. Taking the positive power is injective on the value group, which recovers the valuations of $a$. The converse follows by raising the conjugated diagonal to the power.
