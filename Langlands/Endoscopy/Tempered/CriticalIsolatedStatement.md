# A single symplectic double with an odd orthogonal block

`CriticalIsolatedStatement` treats a row `E` in the symplectic double regime with one index. `E.L.OddOrthogonal` specifies the Arthur series, target `true` and odd block degree. Given the assembled parameter, the degree identification, the finite place product, adjoint sign and sigma statements and `E.Isolated`, it asserts both the reading of the distinguished lifts and `E.Principal` for this row.

The motivation is Arthur §4.5, pp. 207–208, (4.5.11)–(4.5.13), and §6.4, pp. 330–332, (6.4.2). At the opposite target the special determinant condition rules out a reflection on this odd block. One therefore seeks a proper Levi calculation there and the exceptional rank-one expansion at the selected site.

`CriticalRow.Isolated` requires a twisted Hecke diagram and spectral model with induction, separation and parameter data. For any compatible comparison and spectral expansion it requires simple sites, spectra, vanishing outside the simple sites, maximal compact and half-mass conditions, a selected site with its realization, and a determinant character reading with the specified target and character.

For each determinant cover the data must give predictions on the cover satisfying the twisted test after extension by `predict`. At every other detected site in the cover they must supply component forms with the specified determinant description, a descent to general linear factors and a regrouping on the support tests. The selected site must have `CriticalRow.Unpaired` for the same tests, including its lifting model, rank-one expansion and regrouping. These are hypotheses on the models and on the simultaneous family. The conclusion concerns the given row and does not construct those models.
