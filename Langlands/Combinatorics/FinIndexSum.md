# The sum of the indices of a finite interval

`Langlands.Classification.sum_fin_val_real` computes the sum of the real values of all indices in `Fin m` as `m * (m - 1) / 2`. Induction on the length uses `Fin.sum_univ_castSucc` to isolate the last index.
