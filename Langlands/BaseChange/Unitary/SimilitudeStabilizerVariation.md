# Stabilizer variation from a nonsplit centralizer factor

Suppose that the quadratic field does not embed into the fixed centralizer algebra at the stabilizing place. Then `exists_supported_of_no_embedding` supplies representatives of every required obstruction supported there. For even cyclic degree, `IsUnramifiedFieldAt.nonempty_tensor_embedding` embeds the quadratic field into the cyclic coefficient algebra at the same place. Thus `resolution_surjective_of_embedding` and `supported_extension_eq_one` show that each chosen representative becomes trivial in the extended norm quotient.

The translation criterion applies to these representatives. Combining the resulting variation with the ordinary and twisted lift counts and the cohomology maps of `similitudeNormCohomologyMaps` gives `SimilitudeNormFibreCohomology` with the cardinality of the localization kernel.
