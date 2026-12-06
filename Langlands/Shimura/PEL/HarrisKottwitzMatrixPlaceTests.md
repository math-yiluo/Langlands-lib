# Placewise character tests for the Harris matrix packet

The signature unitary group has one matrix factor at each real place of
the totally real field. `harrisMatrixPlaceLie` embeds the complex matrix
Lie algebra of a place into the product, with the indices reversed to
agree with the convention for lower Verma modules.

`harrisMatrixPlaceTests` proves `HarrisMatrixPlaceTestsStatement`. For
every member of the matrix packet and every place, the restricted Lie
action on the compact-finite vectors and the restricted coefficient
action have a common infinitesimal character on that factor. Reversal
induces an automorphism of the factor's enveloping algebra and preserves
its centre. The enveloping map then sends these central elements into
the product centre. Evaluating the common product character there gives
the same scalar in both restricted actions.

In the positive-multiplier range, every point of the matrix centre
corresponds to a central point of the full real similitude group with
multiplier one and the same matrices. The point is obtained by the
inverse norm-one chart, and its membership in the multiplier kernel
follows from `CentralSimpleUnitaryData.normOne_eq_multiplierKer`. The
transported central character at the original matrix point is the full
character at this real point.

These are placewise consequences of the signature product and the packet
conditions in Section 1 of Kottwitz, *On the \(\lambda\)-adic
representations associated to some simple Shimura varieties* (1992),
printed pp. 655 and 657 (PDF pp. 3 and 5).
