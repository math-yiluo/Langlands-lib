# Real charts under changes of finite level

`FixedRealCharts` requires a pair of global charts compatible with the specified levels and using `similitudeBaseRealCoordinates` and `similitudeRestrictedRealCoordinates`. It leaves the scalar torus maps free to depend on the levels.

`exists_fixedRealCharts` strengthens the conclusion of `similitudeArchimedeanChartsAtLevels` by retaining the coordinate equalities in its construction. Take positive powers of integer units in the scalar open subgroups, with the upper exponent a multiple of the lower one. Use the resulting log bases and norm matrix for the torus maps and `chartWithProductHaar` for the real charts. The scalar kernel lemma gives level compatibility. The real coordinates are the stated ones by construction.

`FixedRealCharts.transfer` transports `SimilitudeScalarTransfer` between any two such choices with identical infinite Haar measures on each side. The coordinate equalities identify their tensor expressions. To compare the scalar measures, push the infinite measures to the product coordinates and take first marginals. The compact factors have mass one, so the marginals are the scalar measures themselves. This preserves the scalar pushforward equality even when the torus maps change.
