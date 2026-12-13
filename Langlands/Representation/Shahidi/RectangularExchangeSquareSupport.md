# Compact support in the square target coordinate

Multiplying the transformed source coordinate by the internal Weyl matrix recovers two row blocks \(S=-Yg^{-1}\) and \(T=B+g^{-1}+XYg^{-1}\). The square target coordinate is \(T-g^{-1}+XS\), a continuous function of the pivot, the target column block and the transformed source coordinate.

A nonzero tested source value in the exchanged integral requires an invertible pivot, nonzero coefficients in both Levi blocks and a point in the support of the scalar cutoff. The compact pivot cover, the compact target column set and the compact cutoff support therefore give a uniform compact image for the square target variable. The tested weak integral vanishes outside that image because all its tested integrand values vanish there.

`exists_rectangularExchange_testedIntegral_on` allows any square truncation containing this compact image. Its restricted integral has the same value as the fixed-column integral in Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)* (1984), Proposition 4.5, at excess one.
