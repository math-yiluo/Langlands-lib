# Choice of the level of the auxiliary test

The inducing character of the auxiliary test of Henniart–Herb, *Automorphic induction
for GL(n)*, Appendix A.1 (printed pp. 185–186), is built by `exists_inducingCharacter`.
That construction needs a level `a ≥ 1` at which no nontrivial `M`-th root of unity is
congruent to `1` modulo `ϖ^a` (the hypothesis `hA1`, with `M = N` the matrix size). This
module shows that such a level exists over a nonarchimedean local field `K` with
uniformizer `ϖ`.

## Statements

* `eq_one_of_forall_scalar_mem`: let `N > 0` and `z ∈ Kˣ`. If the scalar matrix of `z`
  lies in the principal congruence subgroup `K_a` of `GL_N(K)` for every `a`, then
  `z = 1`.
* `exists_level_rootsOfUnity`: let `N > 0` and `M > 0`. There is `a ≥ 1` such that
  every `z ∈ Kˣ` with `z^M = 1` whose scalar matrix lies in `K_a` equals `1`.

## Proof

* `eq_one_of_forall_scalar_mem`: for each `a` write the scalar matrix of `z` as the image
  of an integral matrix `g ≡ 1` modulo `ϖ^a` (`exists_sub_one_eq_smul_of_mem_ker`). Its
  diagonal entry shows `z - 1 ∈ ϖ^a O_K`. Since `O_K` is Hausdorff for the `ϖ`-adic
  topology (`isAdicComplete_span_uniformizer`), `z - 1 = 0`.
* `exists_level_rootsOfUnity`: the `M`-th roots of unity in `K` form a finite set, since
  they are roots of `X^M - 1` (`Polynomial.nthRoots`). By the first statement, each
  `z ≠ 1` among them has a level `A(z)` with scalar matrix outside `K_{A(z)}`. Take
  `a = 1 + max_z A(z)`. Since `K_a ≤ K_{A(z)}` (`principalCongruence_antitone`), no
  `z ≠ 1` has its scalar matrix in `K_a`.
