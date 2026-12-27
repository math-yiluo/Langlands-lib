# Rational values of transferred forms on admissible images

Let `C : OrdinaryContext K G S H` be an ordinary endoscopic context: affine group schemes `G`, `S`,
`H` over a field `F`, with `K` an algebraically closed extension of `F`. Write `M_K` for the base
change of a group scheme `M` along `F → K`, `x ⊗ 1` for the image of `x ∈ Lie(M)(F)` in
`Lie(M)(K)` (written `lieKernelMapLinear M (Algebra.ofId F K) x`), and
`κ_M = kernelBaseChangeLinearEquiv F K M K : Lie(M_K)(K) ≃ Lie(M)(K)` for the base change
identification of Lie algebras.

The module shows that rational values of a form on `Lie(S)(F)` move to the endoscopic group `H`
along the admissible embeddings recorded by `C.ImageAt`. Over `K` this uses the isometry property of
admissible embeddings (module `Langlands.Endoscopy.TransferFactor.AdmissibleEmbeddingIsometry`).

## Declarations

- `baseChange_targetMapLinear i t`: for a homomorphism `i : P → M` of affine group schemes over `F`
  and `t ∈ Lie(P)(F)`,
  `κ_M⁻¹ ((di)(t) ⊗ 1) = d(i_K)(κ_P⁻¹ (t ⊗ 1))`, with `i_K = (BC).map i` the base change of `i`.
- `baseChange_targetMapLinear_comm f i s`: for a homomorphism `f : T → T'` of affine commutative
  group schemes, a homomorphism `i : T' → M` of group schemes and `s ∈ Lie(T)(F)`,
  `κ_M (d(i_K)(d(f_K)(κ_T⁻¹ (s ⊗ 1)))) = (di)((df)(s)) ⊗ 1`, where `f_K` is the base change of `f`
  as a homomorphism of commutative group schemes.
- `OrdinaryContext.ImageAt.form_eq [Infinite F] [IsAlgClosed K] C hS Y B hB DS hDS DH hDH hQ t t'`:
  assume `S` is connected reductive (`hS`). Let `Y : C.ImageAt y z` be an admissible image: tori
  `T_H → H` (`Y.Y.i`) and `T → S` (`Y.Z.i`) over `F` and an admissible embedding
  `a : T_H ≅ T` (`Y.a`). Let `B` be a bilinear form on `Lie(S)(F)` invariant under `adjoint S F g`
  for all `g ∈ S(F)` (`hB`), and let `D_H` be a form on `Lie(H_K)(K)` invariant under
  `adjoint H_K K g` for all `g ∈ H_K(K)` (`hDH`). Let `B_K` be the scalar extension of `B` to
  `Lie(S)(K)` (`formExtension B K`), and let `D_S` be a form on `Lie(S_K)(K)` with
  `D_S(a, b) = B_K(κ_S a, κ_S b)` for all `a`, `b` (`hDS`), i.e. the pullback of `B_K` along
  `κ_S`. Assume (`hQ`) that on the toral vectors of the pinned torus of `H_K`, `D_H` equals the
  form obtained by transferring the restriction of `D_S` to the pinned torus of `S_K`
  (`toralForm`) along the transpose of the cocharacter isomorphism `C.ell` (`transferForm`),
  evaluated on coordinates. Then for all `t, t' ∈ Lie(T_H)(F)`,

  `D_H(κ_H⁻¹ ((di_H)(t) ⊗ 1), κ_H⁻¹ ((di_H)(t') ⊗ 1)) = B((di_S)((da)(t)), (di_S)((da)(t')))`,

  the right side viewed in `K` through `algebraMap F K`.

## Proofs

`baseChange_targetMapLinear` applies `κ_M` to both sides. The identification `κ` intertwines the
differential of `i_K` with the differential of `i` over `K`
(`Lie.kernelBaseChangeLinearEquiv_target`), and the differential of `i` commutes with extension of
scalars `F → K` (`lieKernelMapLinear_targetMapLinear`).

`baseChange_targetMapLinear_comm` first identifies the differential of the base change of `f` as a
homomorphism of commutative group schemes with the differential of the base change of the underlying
homomorphism of group schemes (the two agree definitionally). Two applications of
`baseChange_targetMapLinear` then rewrite the left side to `κ_M (κ_M⁻¹ ((di)((df)(s)) ⊗ 1))`.

For `OrdinaryContext.ImageAt.form_eq`: the scalar extension `B_K` is invariant under `S(K)`
(`formExtension_adjoint`, which uses that `S` is connected reductive), so its pullback along `κ_S`
is invariant under `S_K(K)` (`form_baseChange_adjoint`), and by `hDS` so is `D_S`. By
`baseChange_targetMapLinear`, the arguments of `D_H` are `d(i_{H,K})(κ_{T_H}⁻¹ (t ⊗ 1))` and the
same for `t'`. Over the algebraically closed field `K`, the admissible embedding `a` is an isometry
between `D_H` and `D_S` (`IsAdmissibleEmbedding.isometry`, which takes `hDH`, the invariance of
`D_S` and `hQ`), so the left side equals `D_S(d(i_{S,K})(d(a_K)(κ_{T_H}⁻¹ (t ⊗ 1))), …t'…)`, which
by `hDS` is `B_K(κ_S(d(i_{S,K})(d(a_K)(κ_{T_H}⁻¹ (t ⊗ 1)))), κ_S(…t'…))`. By
`baseChange_targetMapLinear_comm`
the two arguments are `(di_S)((da)(t)) ⊗ 1` and `(di_S)((da)(t')) ⊗ 1`, and `B_K` takes the value
`B(u, v)` on `(u ⊗ 1, v ⊗ 1)` (`formExtension_base`).

## Descent from one rational torus

For an affine group scheme `M` locally of finite type and a rational torus `i : T → M`
conjugate over `K` to the pinned torus, `IsConjugatingIso.eq_of_rational_tangent` shows that
symmetric adjoint-invariant forms on `Lie(M_K)(K)` agree if they agree on all pairs of extended
rational tangent vectors of `T`. Here `K` is algebraically closed of characteristic zero.
The two pullbacks to `Lie(T)(K)` agree on basis vectors, since `lieCoordinateBasis` commutes
with extension of scalars and the differential of the inclusion commutes with base change.
Thus the forms agree on all pairs in the image of the tangent of `T_K`.
`IsConjugatingIso.targetMapLinear_eq` and adjoint invariance carry that equality to the pinned
torus. Finally `ToralRestrictionForm.eq_of_toralVector` gives equality on the whole Lie algebra.

For connected reductive `M` over an infinite `F`, `IsConjugatingIso.exists_pairing_of_rational_tangent`
uses the prescribed rational values on `T` to obtain `P : Pairing M` by
`exists_pairing_of_baseChange`. The scalar extension of `P.form` is adjoint-invariant by
`formExtension_adjoint` and has the required values on the rational torus by `formExtension_base`.
The preceding uniqueness argument therefore identifies that extension with the original form.
In particular the descended pairing recovers the original form on all rational vectors.

`OrdinaryContext.exists_pairing_of_image_values` applies this descent to `M = H`: if an admissible
image exists, choose one and use its conjugating isomorphism for the torus of `H`. Every other
admissible image then has the prescribed values, by evaluating the descended form and using
injectivity of `F → K`. If no admissible image exists, apply `exists_pairing_of_baseChange`
with an empty family; the compatibility conclusion has no instances in that case.
