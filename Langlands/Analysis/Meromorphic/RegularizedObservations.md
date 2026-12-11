# Scalar comparisons and weak holomorphy after local regularization

Local scalar meromorphic data can be glued even when the good set varies between charts. `eqOn_of_localMeromorphicData` compares the glued scalar function to another meromorphic function by the identity theorem, then extends the equality by continuity on any open set where the original scalar observation is continuous.

`IsMeromorphicOn.RegularizedObservations` describes a local weakly holomorphic representative of a pointwise regularization of the observations of a vector-valued meromorphic function. The proof multiplies the holomorphic numerator of a local denominator by the given scalar. The denominator identity for each observation extends across the local bad set by continuity. The removable singularity theorem for separating observations then gives the representative. Separation identifies it with the regularized meromorphic values on the original good set.
