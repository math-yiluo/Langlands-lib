# Hermitian forms on the compact blocks of the Harris parabolic

The linear algebra follows from the signature equation for the Harris real matrix model and the isotropic flag in `HarrisWittParabolic`. If the last Witt coordinate vanishes, the two endpoint coordinates in the signature basis are equal. Their positive and negative contributions to the pairing cancel. The resulting pairing is the ordinary Hermitian pairing on the middle coordinates.

The flag ensures that middle coordinate columns and their images belong to the isotropic hyperplane. Applying the similitude equation to pairs of these columns gives `harrisParabolicMiddleBlock_signature`, the matrix identity \(M^\ast M=\nu I\) on the quotient by the isotropic line. At each nondistinguished place the full signature matrix is the identity. Applying the same similitude equation there gives `harrisParabolicOtherBlock_signature`. The proposition `HarrisParabolicLeviFormStatement` collects the identities.
