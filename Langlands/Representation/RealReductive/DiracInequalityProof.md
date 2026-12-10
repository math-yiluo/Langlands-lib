# Proof of Parthasarathy's Dirac inequality

`Langlands/Representation/RealReductive/DiracInequalityProof.lean` proves
`Langlands.RealReductive.Dirac.DiracInequalityStatement`
(`Langlands/Representation/RealReductive/DiracInequalityStatement.lean`) as the theorem
`Langlands.RealReductive.Dirac.diracInequality`. The proof is the computation of
Borel–Wallach 2000, II.6.11 (printed p. 46), carried out in orthonormal frames, and the
positivity step of the proof of II.6.12 (printed pp. 46–47).

## Elementary tensors

`DiracProof.tensorOp T M` is the operator `T ⊗ M` on `V ⊗ ℂᴺ = (Fin N → V)`, given by
`((T ⊗ M) w)_i = ∑_k M_ik T(w_k)`. It is additive and `ℂ`-homogeneous in `T`, in `M` and in
the vector, and it commutes with finite sums. Composition is factorwise:
`(T ⊗ M)((T' ⊗ M') w) = (T T' ⊗ M M') w` (`tensorOp_tensorOp`). The operators of the
statement are elementary tensors: `leftTensor T = T ⊗ 1`, `rightTensor M = 1 ⊗ M`, and
`π(x_a) ⊗ γ_a` is `leftTensor (π x_a) ∘ rightTensor γ_a`.

If `T` and `M` are skew-Hermitian, `T ⊗ M` is symmetric for the tensor product inner product
(`tensorInner_tensorOp`). This holds because `conj(M_ik) = -M_ki` and
`⟨T v, w⟩ = -⟨v, T w⟩`.

## Two facts about the frames

- `IsSkewRepresentation.map_sum_smul`: `π(∑ c_i z_i) = ∑ c_i π(z_i)` for real `c_i`.
- `IsCartanFrame.eq_of_mem_span_k`: if `Z ∈ span y`, then `Z = -∑_i B(Z, y_i) y_i`. Write
  `Z = ∑ c_i y_i` and use `B(y_i, y_j) = -δ_ij`.

## The formula for `D²` (`dirac_sq`)

Put `β(a, b, i) = B([x_a, x_b], y_i)`. Then:

1. `D² = ∑_{a,b} π(x_a)π(x_b) ⊗ γ_aγ_b`.
2. Symmetrize in `(a, b)` using `γ_bγ_a = -2δ_ab - γ_aγ_b` (`IsCliffordFamily.anticomm`).
   Since `[x_a, x_b] ∈ 𝔨` (`bracket_pp`), `π(x_a)π(x_b) - π(x_b)π(x_a) = π[x_a, x_b] =
   -∑_i β(a, b, i) π(y_i)`. This gives
   `2 D² = -∑_{a,b,i} β(a, b, i) π(y_i) ⊗ γ_aγ_b - 2 ∑_a π(x_a)² ⊗ 1`.
3. Put `X = ∑_i π(y_i) ⊗ σ(y_i)`. Expanding `σ(y_i) = -¼ ∑_{a,b} B([y_i, x_a], x_b) γ_bγ_a`,
   invariance and symmetry of `B` give `B([y_i, x_a], x_b) = β(a, b, i)`. Exchanging `a` and
   `b` and using `β(b, a, i) = -β(a, b, i)` gives
   `-4 X = -∑_{a,b,i} β(a, b, i) π(y_i) ⊗ γ_aγ_b`.
4. Hence `D² = -∑_a π(x_a)² ⊗ 1 - 2X`.
5. Put `Q = ∑_a π(x_a)² ⊗ 1`, `Q_𝔨 = ∑_i π(y_i)² ⊗ 1` and `S_𝔨 = ∑_i 1 ⊗ σ(y_i)²`. Expand the
   right-hand side with the elementary tensor rules:
   `π(Ω_𝔤) ⊗ 1 = Q - Q_𝔨`, `Ω_𝔨Δ = -(Q_𝔨 + 2X + S_𝔨)` and `1 ⊗ σ(Ω_𝔨) = -S_𝔨`. So it equals
   `-Q - 2X`, which matches step 4.

## The inequality

`tensorInner_diracOperator`: `D = ∑_a π(x_a) ⊗ γ_a` is symmetric, since each summand is the
tensor product of two skew-Hermitian operators. By `dirac_sq`, the operator
`Ω_𝔨Δ - π(Ω_𝔤) ⊗ 1 - 1 ⊗ σ(Ω_𝔨)` is `D²`. So
`Re ⟨(Ω_𝔨Δ - π(Ω_𝔤) ⊗ 1 - 1 ⊗ σ(Ω_𝔨)) w, w⟩ = Re ⟨D w, D w⟩ = ∑_i ‖(D w)_i‖² ≥ 0`.
