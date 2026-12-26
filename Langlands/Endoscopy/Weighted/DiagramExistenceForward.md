# Rational diagrams for regular matching pairs: the construction

The module `Langlands.Endoscopy.Weighted.DiagramExistenceForward` proves the
forward implication of `DiagramExistenceStatement`. A regular geometric pair
`(gamma, δ)` is joined by a rational diagram. The precise result is

`DiagramExistence.forward`: assume `DiagramMatchingTransportStatement`, a
pinning of the reference `D` and a fixed regular direction of `D.α` on `D.t`.
Let `gamma` be a rational point of `D.H` and `δ` a rational point of the twisted
space `B`, both with commutative geometric centralizers. If
`O.GeometricPair gamma δ`, then `δ ∈ O.diagramLocus gamma`: there is a
`DiagramFrame D` that joins `gamma` and `δ` (`DiagramFrame.Joins`).

The construction follows the descent argument on the page of
`DiagramExistenceStatement` (Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §2.6, p. 125). Throughout, `Ω = F^sep` (algebraically closed since `F`
is perfect), `𝔸 = CommAlgCat.of F Ω`, and Galois descent from `Ω` to `F` is
applied to homomorphisms of affine smooth group schemes through the module
`Langlands.Endoscopy.Weighted.DiagramExistenceDescent`.

## Generic lemmas

These are stated over fields `F ⊆ K` with `K/F` Galois and `K` algebraically
closed.

- `exists_torusIso`: an isomorphism `e : S_K ≅ S₀_K` of base-changed commutative
  groups whose map on `K`-points commutes with the Galois action descends to an
  isomorphism `f : S ≅ S₀` over `F`. The proof applies `descend_of_points` to
  `e.hom`. The descended map is an isomorphism because its base change is one
  (`isIso_of_baseChange`, using that `Spec K → Spec F` is fpqc).
- `exists_restrictIso`: an automorphism `θ` of `G` whose action on points maps
  the points of a smooth closed subgroup `s₀ : S₀ ⟶ G` into themselves, in both
  directions, restricts to an automorphism `β` of `S₀` with
  `s₀ ≫ θ.hom = β.hom ≫ s₀`. The range of `s₀` represents its range subgroup.
  `range_le_of_points` gives that `s₀ ≫ θ.hom` and `s₀ ≫ θ.inv` factor through
  `s₀`. The two factorizations are mutually inverse because `s₀` is a
  monomorphism.
- `isRepresentedBy_of_iso_comp`: a subgroup represented by `e.hom ≫ i` for an
  isomorphism `e` is represented by `i`.
- `hasFixedRegularDirection_transport`: let `c` conjugate the maximal torus `s`
  to `t` by `g` over `Ω`, with the base change of `β` equal to
  `c ≫ α_Ω ≫ c⁻¹` (composition in diagram order).
  Then a fixed regular direction `ν` of `α` on `t` gives the fixed regular
  direction `ν ≫ c⁻¹` of `β` on `s`. The centralizer statement transports along
  the inner automorphism by `g` (`torusCentralizer_of_iso_square`).
- `conjugatesTori_of_points`: if `t(c y) = m s(y) m⁻¹` on points, then `c`
  conjugates `s` to `t` by `m` (`GeometricLie.ConjugatesTori`).
  `conjugatesTori_inv_points`: if `c` conjugates `s` to `t` by `m`, then
  `s(c⁻¹ v) = m⁻¹ t(v) m`.
- `exists_iso_of_conj`: let `c` conjugate `s` to a closed subgroup `t` by `m`,
  where conjugation by `m` on the points of `s` is unchanged when `m` is
  replaced by `σ • m`. Then `c` descends to an isomorphism `f : S ≅ T`
  (`exists_torusIso`, using `affinePointsTarget_galois`).
- `affinePointsTarget_inv_hom`, `affinePointsTarget_hom_inv`, `points_comp3`,
  `points_trans_symm`, `points_hom_inv`: bookkeeping for points of composites
  and inverses.
- `isDiagramQuotient_transport`: the kernel description `IsDiagramQuotient`
  of a quotient `q` of the points of `T` transports to `d ∘ q ∘ e`. Here `e`
  and `d` are bijections of points with `e ∘ β = α ∘ e`.

## Group identities

`conj_descends`, `twisted_shift` and `conj_inv_central` are identities in an
arbitrary group. They are used to absorb central factors and to compare
conjugations by `k⁻¹ g` and `(σ • k)⁻¹ (σ • g)`.

## Steps at the reference

- `theta_t`: `θ ∘ t = t ∘ α` on points (`D.restrict`).
- `theta_cover`: `θ` fixes the image of the simply connected cover of the
  neutral fixed group (`D.neutral`).
- `theta_central`: `θ` maps central points to central points.
- `exists_tori`: let `g, k` be points of `D.G` with a common automorphism `w_σ`
  of the points of `T`, for every `σ`, that realizes conjugation by
  `g (σ • g)⁻¹` and by `k (σ • k)⁻¹` on `t`. Then there are rational maximal
  tori `s : S ⟶ G` and `s₀ : S₀ ⟶ G` and isomorphisms `cS, c₀` over `Ω` that
  conjugate them to `D.t` by `g` and `k`. Moreover the composite
  `cS ≪≫ c₀.symm` conjugates `s` to `s₀` by `k⁻¹ g` and is the base change of a
  rational isomorphism `f : S ≅ S₀`. The tori come from
  `exists_conjugate_torus` (module
  `Langlands.Endoscopy.Weighted.DiagramExistenceTorus`). `f` comes from
  `exists_iso_of_conj`, whose Galois condition is `conj_descends` applied to
  the two descriptions of `w_σ`.
- `exists_restrict`: if `θ(k) = k` and `c₀` conjugates `s₀` to `D.t` by `k`,
  then `θ` restricts to an automorphism `β₀` of `S₀` (`exists_restrictIso`).
  Its condition on points comes from `theta_t`.
- `exists_quotientMap`: let `cS` conjugate `s` to `D.t` by `g` and `dU`
  conjugate `b` to `D.u` by `r`. Assume that for every `σ` an automorphism
  `w_σ` of the points of `T` realizes conjugation by `g (σ • g)⁻¹` on `t` and
  satisfies `u(ξ(w_σ(σ x))) = Int(r (σ • r)⁻¹)(σ • u(ξ x))`. Then
  `cS ≫ ξ ≫ dU⁻¹` is the base change of a rational `π : S ⟶ U'`
  (`descend_of_points`).

## Assembly

`delta_eq` and `gamma_eq` check the two equations of `DiagramFrame.Joins` for
the base point constructed below. `forward` proceeds as follows.

1. Write the pair as `δ = B.conj g (B.left (t a) O.δ)` and
   `gamma = Int(h)(u(ξ a))`. `DiagramMatchingTransportStatement`, applied with
   `h⁻¹`, gives a point `c` of the simply connected cover `D.C` with
   `D.CompatibleTransport c g h⁻¹`. Let `k` be its image in `D.G`.
2. `exists_tori` gives `S, S₀, s, s₀, cS, c₀, f`.
3. Simply connected derived covers. For `D.G`,
   `simplyConnectedDerivedCoverExistence` gives `Gder, Gsc` and the cover. Then
   `exists_central_mul_lift` writes `k⁻¹ g = z g₁'` with `g₁'` the image of a
   point `g₁` of `Gsc` and `z` central. Similarly `h⁻¹ = z' r` with `r` the
   image of a point `r₁` of `D.Hsc` and `z'` central. Central factors do not
   change the conjugations: `conj_central_mul`, `conj_twist_central` from the
   module `Langlands.Endoscopy.Weighted.DiagramExistencePoints`.
4. The endoscopic torus. The third condition of the compatible transport makes
   conjugation by `r (σ • r)⁻¹` preserve the points of `D.u`, using
   surjectivity of `D.quotient`. `exists_conjugate_torus` then gives a rational
   maximal torus `b : U' ⟶ D.H` and `dU` that conjugates it to `D.u` by `r`.
5. The automorphism `β`. `theta_cover` gives `θ(k) = k`, and `exists_restrict`
   gives `β₀` on `S₀`. Set `β = f ≫ β₀ ≫ f⁻¹`, which satisfies the field
   `restrict` of the frame. On points, `β` corresponds to `α` under `cS`. Its
   base change is `cS ≫ α_Ω ≫ cS⁻¹` (`hom_ext_of_points`).
6. The fixed torus. `hasFixedRegularDirection_transport` moves the regular
   direction from `(D.t, D.α)` to `(s, β)`. `exists_fixedTorus` (module
   `Langlands.Endoscopy.Weighted.DiagramExistenceFixed`) then gives `W` and
   `w : W ⟶ S` with `IsTorus W`, `IsConnectedFixed β w` and centralizer `S`.
7. The quotient. `exists_quotientMap` gives `π`. The field `compare` follows
   from `f_Ω = cS ≫ c₀⁻¹`, and `IsDiagramQuotient Ω β π` comes from
   `D.quotient` by `isDiagramQuotient_transport`.
8. The conjugations. `(𝕋).mapIso f` conjugates `s` to `s₀` by `g₁'`, since
   `k⁻¹ g = z g₁'` with `z` central (field `first`). `c₀` conjugates `s₀` to
   `D.t` by `k` (field `second`), and `dU` conjugates `b` to `D.u` by `r`
   (field `endoscopic`).
9. The base point. The central `z` lies in the image of `D.t`
   (`DiagramGeometricClassProof.mem_range_of_commute`), say `z = t(ζ₀)`. Let
   `a'` be the point of `S` with `cS(a') = a · ζ₀⁻¹ α(ζ₀)`. The correction
   `ζ₀⁻¹ α(ζ₀)` lies in the kernel of `ξ` (`D.quotient`), so `π(a')` is
   `dU⁻¹(ξ a)`.
   - `delta_eq` proves `δ = B.conj g₁' (B.left (s₀(f a')) O.δ)`. Write
     `B.conj` through `O.action` (`DiagramGeometricClassProof.conj_left`) and
     substitute `g = k z g₁'`. Then `θ(k) = k`, `t(ζ₀⁻¹ α ζ₀) = z⁻¹ θ(z)` and
     `twisted_shift` complete the computation.
   - `gamma_eq` proves `gamma = b(π a')`. By `conj_inv_central`,
     `Int(h) = Int((z' r)⁻¹)` agrees with `Int(r⁻¹)` on `u(ξ a)`, and
     `b(dU⁻¹ v) = r⁻¹ u(v) r`.

   Rationality of `gamma` and `δ` is a hypothesis, so these points and the
   frame give `DiagramFrame.Joins`.

The two equations are separate lemmas because Lean's heartbeat limit applies
to a whole declaration.
