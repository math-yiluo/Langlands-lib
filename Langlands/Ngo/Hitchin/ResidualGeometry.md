# A kernel criterion for a proper Deligne–Mumford residual product

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.15.1,
pp. 85–86, studies the product after removing lattices and then the
remaining translations on the global Picard factor. The criterion here
is derived for the scheme presentation with a framed Picard group $E$.
It separates the geometry of this group from the construction of a
proper family of representatives.

For a residual product $R$ write $G=D\times M$ for the product of the
local group with the change-of-frame group, $Y$ for the local space and
$s:G\to E$ for the shift on $E$. A `ShiftQuotient` specifies a smooth
surjective homomorphism $f:E\to L$ with $L$ separated over the base
and a surjective étale map $q:G\to\ker f$ whose composite with the
inclusion is $s$. The kernel is scheme-theoretic. Since the inclusion
is monic and $s$ preserves multiplication, so does $q$. The definition
`parameterHom` equips $q$ with the resulting group homomorphism structure.

Assume $D,M$ affine and $E$ separated over the base. Then $G$ is affine
and $\ker f$ separated over the base, so $q$ is quasi-compact. Over a
locally Artinian base, `finite` proves that $q$ is finite. Indeed the
kernel of $q$ is quasi-compact and étale over the base by pullback along
the unit. Hence it is finite. The theorem `isFinite_of_finite_kernel`
then descends finiteness along $q$ itself, a faithfully flat
quasi-compact cover. For separated $Y$ this gives `separatedStack` by
the proper shift criterion in `ResidualSeparated`.

When $D,M$ are also smooth and $Y$ separated, `deligneMumford` uses the
étale slices in `ResidualSlice` over an arbitrary base. Finally, assume
an algebraically closed ground field and $Y,E$ locally of finite type.
Given a family on a proper scheme meeting every quotient object over
this field up to isomorphism, `properDM` proves that the quotient stack
is Deligne–Mumford and proper. It applies `ProperFamily.isProperStack`
using the smooth product chart, separatedness and local finite type.
The smooth quotient, the étale cover of its kernel and the proper family
are geometric inputs to this criterion.
