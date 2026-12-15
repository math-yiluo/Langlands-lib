# Cuspidal labels on interval charts

`HeightIntervalChart.HasDatumLabels S L` requires each interval to have the positive rank of its label and every slot in it to have that label as its original cuspidal class, including the rank index. This gives an invariant for the interval joins in the residual Gram calculation. It is derived from the slot parametrization in `GeneralLinearResidualIntervalJoinSlots` and the single-interval condition in `GeneralLinearResidualDatumIntervalBound`.

The singleton chart has its original labels. A join of equally labelled intervals inherits the labels of the surviving indices. To check this, `intervalJoinSlotEquiv_label` passes to the inverse bijection on slots. Outside the joined interval the label is unchanged. Inside it the two parts of the concatenation carry equal labels. The join statement is conditional on this equality and makes no assertion about which poles occur.

The labels imply rank compatibility by taking the rank index. If there is just one interval, all slot indices project to the same interval, giving `HasCommonDatumClass F S`. Thus `labelledPlane_zero_mem` applies the weighted plane estimate at zero to any measurable up to null sets, polynomially bounded coefficient under the smooth compact support assumptions on the height test.
