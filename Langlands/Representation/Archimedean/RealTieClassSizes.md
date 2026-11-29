# Recovering the real tie-class sizes from the repeated exponent list

`RealTieClassSizes.realTieClassSizes` shows that ordered nonempty tie partitions with the same repeated real block exponent list have the same number of classes and the same ranks at corresponding class indices. The repeated list of a flattened family is the concatenation of the repeated lists of its classes. Each class list is nonempty because its original class has positive rank. Within a class all entries agree, and adjacent classes have different boundary entries by strict decrease.

`List.splitBy_flatten` identifies this family with the runs recovered by splitting the repeated exponent list at changes of value. The length of the repeated list of each class is its rank. Mapping length over the equal run lists gives equal rank lists and then equal class sizes.
