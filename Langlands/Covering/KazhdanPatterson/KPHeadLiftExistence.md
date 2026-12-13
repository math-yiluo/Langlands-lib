# Existence for each compatible character

`exists_kpHead_of_lift` gives the existence step of Zou's Proposition 3.16, assuming the fixed-character correspondence, linear uniqueness and covering product calculus. Suppose every head of the given segment lifts to the same essentially square-integrable linear representation with scalar character $ω$ trivial on $μ_n$.

First take a head at some character using `KPCuspidalSegment.exists_socle_head_hilbertFamily` and `kpSegmentSocleHead`. For this head `kpScalarPower_of_head_lift` identifies the central character on $s(z^n I)$ with $ω(z)$. The prescribed genuine character has these same values by hypothesis. Thus `exists_kpHead_of_agree_scalarPowers` supplies a head for that character.
