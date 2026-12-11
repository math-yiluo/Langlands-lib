# Iwasawa decomposition of the similitude group

Let `C : SimilitudeModel S n` be a local model of a unitary similitude group, with
similitude group `C.G`, upper triangular Borel subgroup `C.B` and hyperspecial level
`C.K` (the integral similitudes).

## Main results

* `SimilitudeModel.exists_mul_mem_B`: for every `g ∈ C.G` there is `k ∈ C.K` with
  `g k ∈ C.B`; so `C.G = C.B · C.K` (Iwasawa decomposition).
* `hasCompactCosetCover_B` and `compactSpace_leftQuotient_B`: since `C.K` is compact, the
  quotient of `C.G` by the Borel subgroup of `C.principalSeriesBorel` is compact.

## Proof

The decomposition is made one component `w ∈ C.unitary.W` at a time, by induction over
finite sets of components (`IsUpperAt g w`: the `w`-component of `g` is upper triangular).
At each step `g` is multiplied by an element of `C.K` that is the identity at all
components other than `w` and `w̄`, so components already made upper triangular stay so
(`isUpperAt_mul_of_eq_one`).

* At a component with `w̄ = w` (`exists_upper_fixed`), the component of `g` is a similitude
  of the antidiagonal Hermitian form over `B_w` with its involution, and
  `AntidiagonalIwasawa.antidiagonalIwasawa` gives an integral isometry `V` of that form with
  `g_w V` upper triangular. Extended by `1` at the other components, `V` is an integral
  isometry of the whole tuple (`adjoint_apply_eq_one`, `adjoint_mem_order`) and so comes
  from an element of `C.K` of multiplier one (`exists_mem_K_of_isometry`).
* At a component with `w̄ ≠ w` (`exists_upper_split`), the Iwasawa decomposition of
  `GL_n(B_w)` (`GeneralLinear.Iwasawa.exists_mul_upperTriangular`) gives an integral `k₀`
  with `g_w k₀` upper triangular; the tuple equal to `k₀` at `w`, to the inverse adjoint of
  `k₀` at `w̄` and to `1` elsewhere is an integral isometry, hence an element of `C.K`.
  The similitude equation then makes the `w̄`-component upper triangular as well
  (`isUpperAt_bar`): it is a scalar multiple of the inverse adjoint of the
  `w`-component, and transposition about the antidiagonal preserves upper triangular
  matrices.

The Iwasawa decomposition `G = B K` for a hyperspecial (special) maximal compact subgroup
is due to Bruhat and Tits; see Tits, *Reductive groups over local fields*, Corvallis
Proc. Symp. Pure Math. 33 (1979), §3.3.2.
