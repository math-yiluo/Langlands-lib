# Changing the character of the inducing tensor

The argument for prescribing a character in Zou's Proposition 3.16 uses the criterion for the central character of a metaplectic tensor product. Under `KPProductCalculus`, choose the block comparison with trivial cochain. The existing tensor gives the values required on scalar powers by `kpTensor_centralCharacter_values`. A genuine character agreeing on these elements satisfies the same criterion, so `exists_kpTensor_of_centralCharacter_values` supplies a new tensor for the original comparison map and factors.

`inducing_of_agree_scalarPowers` extracts an inducing tensor from a segment head and applies this argument. Irreducibility of the base gives irreducibility of each segment member.

For the Jacquet formulas, `kpSocle_of_head` supplies a socle for the original character under the segment socle and head hypothesis. It uses `IsKPSegmentHead.exists_kpSegmentSocle` to pass to the two inducing orders and takes the socle from the hypothesis.
