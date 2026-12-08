# A normalizing function for the block Levi subgroup

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviNormalizer`.

- `borelHaar_regular`, `borelHaar_isMulRightInvariant`: for a σ-finite Haar measure `μT` on
  `Fˣ` and an additive Haar measure `μ` on `F`, the Haar measures `borelHaar μT μ n` of
  `ParabolicIwasawa` are regular and right invariant
  (`Langlands.Archimedean.isMulRightInvariant_archimedeanGL`).
- `Langlands.BaseChange.isMulRightInvariant_map_continuousMulEquiv`: the image of a right invariant measure under a
  continuous group isomorphism is right invariant.
- `exists_levi_normalizer`: for a σ-finite Haar measure `μT` on `Fˣ` and an additive Haar
  measure `μ` on `F`, there is a continuous `β ≥ 0` on `GL_N(F)` with
  `∫_M β(ι_B(m) g) dm = 1` for every `g`, for the product of the measures `borelHaar μT μ` of the
  blocks. It is the Library's `QuotientIntegration.exists_continuous_isNormalizingFunction` for
  the closed subgroup `B.leviSubgroup F` with the image of that product measure under
  `B.leviEquivContinuous F`, which is Haar and right invariant.
