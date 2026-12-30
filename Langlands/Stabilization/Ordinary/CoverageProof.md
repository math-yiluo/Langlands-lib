# Coverage of centrally projected norm-one tests

`Langlands.Stabilization.Ordinary.RealizedLevels.coverage` proves `CoverageStatement F G Z ζ Lv` for the data in `RealizedLevels`. Fix a component and a matching central datum satisfying `ArchFits`, and take one level satisfying `OutsideFits`.

Choose an ambient Hecke lift of the norm-one test by `toNormOne_surjective`. The lemma `eventually_fits` uses compactness and openness at the given level to produce a single finite threshold. At every compatible level containing this threshold and all infinite places, `Spectral.project_eq_extend_levelSlice` then recovers the projection by extension of its restriction by the outside unit.

It remains to identify that restriction. `Coverage.levelSlice_mem_range` gives a tensor whose evaluation on the local height domain is the restriction. Its proof extends the central projection off the height domain, checks joint smoothness at infinity, and interpolates only the finite variables. The tensor has one archimedean factor in each elementary summand, shared by all infinite places. Substitution into the extension identity gives the claimed equality. The threshold is independent of the later level, while the tensor may depend on it.
