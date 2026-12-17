# Twisting and change of coefficients

The operation of twisting a framed torsor in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.3, pp. 41–42, is functorial in the test
algebra. Here the twisting group and the homomorphism to the structure
group are general, as in `PicardAction`.

`Framed.IntegralAction.map` pulls back a commuting action and restricts it
along the comparison isomorphism for the twisting group. Pullback adjunction
identifies its values on a test scheme with the old action on the same scheme
over the old disc. This proves commutation with the structure group action.
Naturality of the two group comparisons and the formula for the pulled-back
frame then give the inverse-action formula on the puncture.

`mapTwist` pulls back the quotient torsor and its quotient map, transporting
both structure groups along the comparisons. The formula for the pullback of
a map from a fibre product gives equality of frames in `map_twist`.

For affine structure group and flat affine twisting group, `Picard.map_act`
uses this equality on representatives of both classes. It assumes existence
of twisted torsors and stability of each set of points of the subfunctor.
The formula applies even if the integral actions chosen on the two discs
were chosen independently, by `Picard.act_val`.
