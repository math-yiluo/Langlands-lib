# Scalar compatibility for a lifted segment head

`kpScalarPower_of_head_lift` specializes the scalar compatibility argument for Zou's correspondence to a covering segment head. Assume the fixed-character correspondence and uniqueness of the linear lift. The head has the central character used to define it by `IsKPSegmentHead.hasCentralCharacter` and is essentially square-integrable by `kpSegmentEssentialSquareIntegrability`. For an essentially square-integrable linear lift with scalar character trivial on the roots of unity, `scalarPowerLift_character_of_lift` then gives equality of the two characters on scalar powers.

`kpLinearProperties_reindex` transports essential square-integrability and the scalar character of the linear representation along an equality of ranks. Eliminating the equality reduces the reindexing to the identity.
