# Base transfer at orders zero and two

This is the order $(0,2)$ case of the simple base count comparison derived
from Halleck-Dubé, Lemma 16.21, pp. 159–160. The inducing root product has
order zero and the Levi root product has order two. We work in prime
characteristic prime to the order of the ambient Weyl group, with an
integral regular parameter, a normalized local Lie family, and the local
induced model for the base subsystem.

`doubleBaseLocus` consists of integral parameters for which the rational
Levi discriminant has order two. `base_ord_iff` identifies any integer
order of this discriminant with the valuation of the corresponding root
product. The proof diagonalizes the base point and uses regularity to
apply the valuation formula on nonzero ground field elements. For a
single pair of order one over the inertia fixed field,
`exists_poleCoordinates` combines unramified diagonalization and the
order-two condition to supply the coordinates used in the count.

In `RootInduction.baseCount_of_two`, the two product orders force the
point to be unramified with just one exceptional pair outside the inducing
subsystem. Choose its ground field root square and write $q$ for the
residue field size. The local character has value one on the distinguished
class. If the square splits, the pole sum gives $(q-1)+1=q$. Otherwise
`classes_of_nonsquare` identifies a class of character value $-1$, and
`CentralizerChart.mem_torusSupport` supplies its fixed torus representative.
The nonsquare sum gives $(q+1)-1=q$.

Every root on the induced side has unit value by the order-zero hypothesis.
The unit orbit calculation therefore gives stable count one.
`RootInduction.countTransfer_of_two` combines these evaluations to prove
nonvanishing and the count comparison with exponent one.
