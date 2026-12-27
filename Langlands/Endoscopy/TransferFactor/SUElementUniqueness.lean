import Langlands.Endoscopy.Rigid.TorusPointFactorization
import Langlands.Geometry.Building.KPCharacterCongruence
import Langlands.Geometry.Building.KPCoverImageReduction
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.TransferFactor.TorusTransporter
import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.Endoscopy.TransferFactor.SplittingPoints
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.Endoscopy.TransferFactor.ChoicePointNormalization

/-! # Uniqueness of the element `s_U` of Langlands–Shelstad §3.4

For the quotient `U` of `T_sc × T'_sc` by the antidiagonal center (`IsInvariantQuotient`), a
character `κ` of `X_*(U)` satisfying the last two conditions of `IsSUElement` for a map `φ` of
cocharacter lattices realized by conjugation in `G_sc(K)` is determined by its restriction along
`right` (`eq_of_isInvariantQuotient_of_saturation`). The maps `φ` of `IsSUElement` are so realized
(`exists_scTorusPoints_cocharacterEval_conj`). -/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Endoscopy.Rigid
  GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Exponent

variable {S S' : CommGroupScheme (Spec (CommRingCat.of F))}

/-- If `f : S → S'` is injective on cocharacters, every character of `S_K` has a positive multiple
pulled back from `S'_K`, with one multiple for all characters. -/
theorem exists_pullback_eq_nsmul [IsSepClosure F K] (hS : IsTorus S.toGrp)
    (hS' : IsTorus S'.toGrp) (f : S ⟶ S') (hf : Function.Injective (latticeMap (K := K) f)) :
    ∃ c : ℕ, 0 < c ∧ ∀ α : characterLattice (baseChanged F K S),
      ∃ χ : characterLattice (baseChanged F K S'),
        characterLattice.pullback ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) χ =
          c • α := by
  have hSK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S hS
  have hS'K := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S' hS'
  obtain ⟨_, _⟩ := hSK.free_finite_cocharacterLattice
  obtain ⟨_, _⟩ := hS'K.free_finite_cocharacterLattice
  obtain ⟨m, hm, r, hr⟩ :=
    TorusSurjectionIsogenySection.exists_leftInverse_zsmul_of_injective (latticeMap (K := K) f) hf
  have : (latticePairing (baseChanged F K S')).IsPerfPair := hS'K.isPerfPair_latticePairing
  have key : ∀ α : characterLattice (baseChanged F K S),
      ∃ χ : characterLattice (baseChanged F K S'),
        characterLattice.pullback ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) χ =
          m • α := by
    intro α
    refine ⟨(latticePairing (baseChanged F K S')).toPerfPair.symm
      (latticePairing (baseChanged F K S) α ∘ₗ r), ?_⟩
    apply hSK.isPerfPair_latticePairing.bijective_left.injective
    ext y
    rw [← latticePairing_latticeMap]
    change (latticePairing (baseChanged F K S')).toPerfPair
      ((latticePairing (baseChanged F K S')).toPerfPair.symm
        (latticePairing (baseChanged F K S) α ∘ₗ r)) (latticeMap f y) = _
    rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, hr, map_zsmul, map_zsmul,
      LinearMap.smul_apply]
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, fun α => ?_⟩
  obtain ⟨χ, hχ⟩ := key α
  rcases Int.natAbs_eq m with h | h
  · exact ⟨χ, by rw [hχ, ← natCast_zsmul, ← h]⟩
  · refine ⟨-χ, ?_⟩
    rw [map_neg, hχ, ← natCast_zsmul, ← neg_smul]
    congr 1
    linarith

/-- **Homomorphisms from `K^×` into the kernel of an isogeny are trivial.** If `f : S → S'` is a
homomorphism of tori that is injective on cocharacters and `D : K^× → S(K)` a homomorphism with
`f ∘ D = 1`, then `D = 1`: its values are killed by a fixed positive integer, and `K^×` is
divisible. -/
theorem monoidHom_eq_one_of_affinePointsTarget [CharZero F] [IsSepClosure F K]
    (hS : IsTorus S.toGrp) (hS' : IsTorus S'.toGrp) (f : S ⟶ S')
    (hf : Function.Injective (latticeMap (K := K) f))
    (D : Kˣ →* affinePoints S.toGrp (CommAlgCat.of F K))
    (hD : ∀ x,
      affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) (D x) = 1)
    (x : Kˣ) : D x = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have hSK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S hS
  obtain ⟨c, hc, hχ⟩ := exists_pullback_eq_nsmul hS hS' f hf
  -- `x = y ^ c`
  obtain ⟨y, hy⟩ : ∃ y : Kˣ, y ^ c = x := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hc
    have h : y ≠ 0 := by
      intro he
      apply x.ne_zero
      rw [← hy, he, zero_pow hc.ne']
    exact ⟨Units.mk0 y h, Units.ext (by simpa using hy)⟩
  obtain ⟨z, hz⟩ := (basePointsEquiv F K S).surjective (D y)
  have hz1 := hD y
  rw [← hz] at hz1
  change affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
    (GaloisPointComparison.baseChangeCoeffEquiv F K S.toGrp z) = 1 at hz1
  rw [← GaloisPointComparison.baseChangeCoeffEquiv_map, MulEquiv.map_eq_one_iff] at hz1
  rw [← hy, map_pow, ← hz, ← map_pow, MulEquiv.map_eq_one_iff]
  apply Langlands.Geometry.Building.eq_one_of_rationalCharacters_of_isSplitTorus _ hSK
  intro α
  obtain ⟨χ, hχα⟩ := hχ α
  rw [map_pow, ← rationalCharacterEval_nsmul, ← hχα]
  show rationalCharacterEval (characterRestrict _ χ) z = 1
  rw [rationalCharacterEval_characterRestrict]
  have hz2 : rationalPoints.map
      (Additive.toMul ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)) z = 1 := hz1
  rw [hz2, map_one]

end Exponent

section Conjugation

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- **Conjugation of cocharacters lifts to the simply connected cover.** Let `x ∈ G_sc(K)`, and let
`ν`, `ν'` be cocharacters of the preimages `T_sc`, `T'_sc` of two maximal tori `T`, `T'`. If
`Int(π(x))` carries the image of `ν` in `X_*(T)` to that of `ν'` in `X_*(T')` on `K`-points of `G`,
then `Int(x)` carries `ν` to `ν'` on `K`-points of `G_sc`. -/
theorem scTorusPoints_cocharacterEval_conj [CharZero F] [IsSepClosure F K]
    (a : AlgebraicFundamentalGroup.Choice F G) {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    (x : affinePoints a.cover (CommAlgCat.of F K))
    (ν : (choiceWithTorus a i hi).scLattice K) (ν' : (choiceWithTorus a i' hi').scLattice K)
    (h : ∀ w : Kˣ, torusPoints F K (choiceWithTorus a i' hi')
        (cocharacterEval ((choiceWithTorus a i' hi').corootMap K ν') w) =
      coverPoints F K a x * torusPoints F K (choiceWithTorus a i hi)
        (cocharacterEval ((choiceWithTorus a i hi).corootMap K ν) w) * (coverPoints F K a x)⁻¹)
    (w : Kˣ) :
    scTorusPoints F K (choiceWithTorus a i' hi') (cocharacterEval ν' w) =
      x * scTorusPoints F K (choiceWithTorus a i hi) (cocharacterEval ν w) * x⁻¹ := by
  have hsq₁ : ∀ w,
      coverPoints F K a (scTorusPoints F K (choiceWithTorus a i hi) (cocharacterEval ν w)) =
        torusPoints F K (choiceWithTorus a i hi)
          (cocharacterEval ((choiceWithTorus a i hi).corootMap K ν) w) := by
    intro w
    have := scTorusPoints_square F K (choiceWithTorus a i hi) (cocharacterEval ν w)
    rw [affinePointsTarget_cocharacterEval] at this
    exact this.symm
  have hsq₂ : ∀ s, coverPoints F K a (scTorusPoints F K (choiceWithTorus a i' hi') s) =
      torusPoints F K (choiceWithTorus a i' hi')
        (affinePointsTarget (choiceWithTorus a i' hi').scTorus.toGrp
          (CommGroupScheme.groupHom (choiceWithTorus a i' hi').scToTorus)
          (CommAlgCat.of F K) s) := by
    intro s
    exact (scTorusPoints_square F K (choiceWithTorus a i' hi') s).symm
  have hB : ∀ w : Kˣ, ∃ s, scTorusPoints F K (choiceWithTorus a i' hi') s =
      x * scTorusPoints F K (choiceWithTorus a i hi) (cocharacterEval ν w) * x⁻¹ := by
    intro w
    apply exists_scTorusPoints_eq F K (choiceWithTorus a i' hi') _
      (cocharacterEval ((choiceWithTorus a i' hi').corootMap K ν') w)
    rw [h w]
    change coverPoints F K a
      (x * scTorusPoints F K (choiceWithTorus a i hi) (cocharacterEval ν w) * x⁻¹) = _
    rw [map_mul, map_mul, map_inv, hsq₁]
  choose s hs using hB
  have hs_one : s 1 = 1 := by
    apply scTorusPoints_injective F K (choiceWithTorus a i' hi')
    rw [hs, cocharacterEval_one, map_one, map_one, mul_one, mul_inv_cancel]
  have hs_mul : ∀ w₁ w₂, s (w₁ * w₂) = s w₁ * s w₂ := by
    intro w₁ w₂
    apply scTorusPoints_injective F K (choiceWithTorus a i' hi')
    rw [map_mul, hs, hs, hs, cocharacterEval_mul, map_mul]
    group
  -- `s w` and `ν'(w)` have the same image in `T'(K)`
  have himage : ∀ w, affinePointsTarget (choiceWithTorus a i' hi').scTorus.toGrp
      (CommGroupScheme.groupHom (choiceWithTorus a i' hi').scToTorus) (CommAlgCat.of F K) (s w) =
        affinePointsTarget (choiceWithTorus a i' hi').scTorus.toGrp
          (CommGroupScheme.groupHom (choiceWithTorus a i' hi').scToTorus) (CommAlgCat.of F K)
          (cocharacterEval ν' w) := by
    intro w
    apply torusPoints_injective (K := K) (choiceWithTorus a i' hi')
    rw [← hsq₂, hs, affinePointsTarget_cocharacterEval, map_mul, map_mul, map_inv, hsq₁]
    exact (h w).symm
  let D : Kˣ →* affinePoints (choiceWithTorus a i' hi').scTorus.toGrp (CommAlgCat.of F K) :=
    { toFun := fun w => (s w)⁻¹ * cocharacterEval ν' w
      map_one' := by rw [hs_one, cocharacterEval_one, inv_one, one_mul]
      map_mul' := fun w₁ w₂ => by
        rw [hs_mul, cocharacterEval_mul, mul_inv, mul_mul_mul_comm] }
  have hD : ∀ w, D w = 1 := by
    apply monoidHom_eq_one_of_affinePointsTarget (choiceWithTorus a i' hi').scPreimage_isTorus
      (choiceWithTorus a i' hi').isMaximal.1
      (choiceWithTorus a i' hi').scToTorus ((choiceWithTorus a i' hi').corootMap_injective K)
    intro w
    change affinePointsTarget _ _ _ ((s w)⁻¹ * cocharacterEval ν' w) = 1
    rw [map_mul, map_inv, himage, inv_mul_cancel]
  have := hD w
  change (s w)⁻¹ * cocharacterEval ν' w = 1 at this
  rw [inv_mul_eq_one] at this
  rw [← this, hs]

end Conjugation

section ConjugatingIso

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The evaluation `Splitting.eval` of a cocharacter at a unit is `cocharacterEval`. -/
theorem splittingEval_eq_cocharacterEval (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (lam : Ylat F K S) (w : Kˣ) : Splitting.eval S lam w = cocharacterEval lam w := by
  rw [Splitting.eval, basePoints_eq_baseChangeCoeffEquiv']
  rfl

/-- If `e`, `e'` are the conjugations by `h`, `h'` of the torus of a pinning onto `T_K`, `T'_K`,
then `e' ∘ e⁻¹` is the conjugation by `h' h⁻¹` on the values of cocharacters of `T`. -/
theorem affinePointsTarget_cocharacterEval_conj [IsAffineHom G.X.hom]
    (d : GaloisPinningData F K G) {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    {e' : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (he : IsConjugatingIso d i h e) (he' : IsConjugatingIso d i' h' e')
    (lam : Ylat F K T) (w : Kˣ) :
    affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
        (cocharacterEval (lam ≫ e.inv ≫ e'.hom) w) =
      (h' * h⁻¹) * affinePointsTarget T.toGrp i (CommAlgCat.of F K) (cocharacterEval lam w) *
        (h' * h⁻¹)⁻¹ := by
  have h1 := Splitting.conjugating_eval d he' (lam ≫ e.inv) w
  have h2 := Splitting.conjugating_eval d he (lam ≫ e.inv) w
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, splittingEval_eq_cocharacterEval] at h2
  rw [Category.assoc, splittingEval_eq_cocharacterEval] at h1
  rw [h1, h2]
  group

private theorem conj_mul_of_commute {A : Type*} [Group A] {p q y : A} (hc : Commute q y) :
    p * q * y * (p * q)⁻¹ = p * y * p⁻¹ := by
  rw [mul_inv_rev, mul_assoc p q y, hc.eq]
  group

/-- **The isomorphism `φ_sc` of an `s_U` datum is a conjugation in `G_sc(K)`.** If `e`, `e'` are
the conjugations by `h`, `h'` of the torus of a pinning onto `T_K`, `T'_K`, and `φ` is a map of
cocharacters of `T_sc`, `T'_sc` lifting `e' ∘ e⁻¹`, then there is one `x ∈ G_sc(K)` with
`φ(ν)(w) = x ν(w) x⁻¹` for all `ν` and `w ∈ K^×`: write `h' h⁻¹ = π(x) t` with `t ∈ T(K)`. -/
theorem exists_scTorusPoints_cocharacterEval_conj [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K] [CharZero F] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) (d : GaloisPinningData F K G)
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    {e' : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (he : IsConjugatingIso d i h e) (he' : IsConjugatingIso d i' h' e')
    (φ : (choiceWithTorus a₀ i hi).scLattice K →+ (choiceWithTorus a₀ i' hi').scLattice K)
    (hφ : ∀ ν, (choiceWithTorus a₀ i' hi').corootMap K (φ ν) =
      (choiceWithTorus a₀ i hi).corootMap K ν ≫ e.inv ≫ e'.hom) :
    ∃ x : affinePoints a₀.cover (CommAlgCat.of F K), ∀ ν (w : Kˣ),
      scTorusPoints F K (choiceWithTorus a₀ i' hi') (cocharacterEval (φ ν) w) =
        x * scTorusPoints F K (choiceWithTorus a₀ i hi) (cocharacterEval ν w) * x⁻¹ := by
  obtain ⟨x, t, hxt⟩ := exists_coverPoints_mul_torusPoints (choiceWithTorus a₀ i hi) (h' * h⁻¹)
  refine ⟨x, fun ν => scTorusPoints_cocharacterEval_conj a₀ i hi i' hi' x ν (φ ν) (fun w => ?_)⟩
  have hxt' : h' * h⁻¹ =
      coverPoints F K a₀ x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t := hxt
  have key := affinePointsTarget_cocharacterEval_conj d he he'
    ((choiceWithTorus a₀ i hi).corootMap K ν) w
  rw [← hφ, hxt'] at key
  exact key.trans (conj_mul_of_commute ((Commute.all _ _).map _))

end ConjugatingIso

section Saturation

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- **`X_*(U)` is spanned by `right_* X_*(T'_sc)` and the saturation of the subtorus lattice.**
Let `U` be the quotient of `T_sc × T'_sc` by the antidiagonal center (`IsInvariantQuotient`),
and let `φ : X_*(T_sc) → X_*(T'_sc)` be realized by conjugation by one `x ∈ G_sc(K)`. Then every
`μ ∈ X_*(U)` satisfies `n (μ - right_* c) = right_*(φ ν) - left_* ν` for some `c`, `ν` and
`n ≠ 0`: write `n μ = left_* a + right_* b`; on `μ_n(K)` the points `a(ζ)`, `b(ζ)` are `z⁻¹`,
`z` for a central `z`, so `(b + φ a)(ζ) = z x z⁻¹ x⁻¹ = 1` and `b + φ a ∈ n X_*(T'_sc)`. -/
theorem exists_zsmul_sub_eq_of_isInvariantQuotient [CharZero F] [IsSepClosure F K]
    (a : AlgebraicFundamentalGroup.Choice F G) {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    (left : (choiceWithTorus a i hi).scTorus ⟶ U) (right : (choiceWithTorus a i' hi').scTorus ⟶ U)
    (hq : IsInvariantQuotient F K (choiceWithTorus a i hi).scInclusion
      (choiceWithTorus a i' hi').scInclusion left right)
    (φ : (choiceWithTorus a i hi).scLattice K →+ (choiceWithTorus a i' hi').scLattice K)
    (x : affinePoints a.cover (CommAlgCat.of F K))
    (hx : ∀ ν (w : Kˣ), scTorusPoints F K (choiceWithTorus a i' hi') (cocharacterEval (φ ν) w) =
      x * scTorusPoints F K (choiceWithTorus a i hi) (cocharacterEval ν w) * x⁻¹)
    (y : Ylat F K U) :
    ∃ (c : (choiceWithTorus a i' hi').scLattice K) (ν : (choiceWithTorus a i hi).scLattice K)
      (n : ℤ), n ≠ 0 ∧
        n • (y - latticeMap right c) = latticeMap right (φ ν) - latticeMap left ν := by
  obtain ⟨n, hn, s₁, s₂, hP⟩ := exists_section_nsmul_of_onto
    (choiceWithTorus a i hi).scPreimage_isTorus (choiceWithTorus a i' hi').scPreimage_isTorus
    hq.isTorus left right hq.onto
  have key : ∀ ζ : Kˣ, ζ ^ (n : ℕ) = 1 → cocharacterEval (s₂ y + φ (s₁ y)) ζ = 1 := by
    intro ζ hζ
    have h1 : affinePointsTarget _ (CommGroupScheme.groupHom left) (CommAlgCat.of F K)
          (cocharacterEval (s₁ y) ζ) *
        affinePointsTarget _ (CommGroupScheme.groupHom right) (CommAlgCat.of F K)
          (cocharacterEval (s₂ y) ζ) = 1 := by
      rw [affinePointsTarget_cocharacterEval, affinePointsTarget_cocharacterEval,
        ← cocharacterEval_add, hP, natCast_zsmul, cocharacterEval_eq_one_of_pow _ hζ]
    obtain ⟨z, hz1, hz2⟩ := (hq.kernel _ _).1 h1
    apply scTorusPoints_injective F K (choiceWithTorus a i' hi')
    have hz1' : scTorusPoints F K (choiceWithTorus a i hi) (cocharacterEval (s₁ y) ζ) =
      z.val⁻¹ := hz1
    have hz2' : scTorusPoints F K (choiceWithTorus a i' hi') (cocharacterEval (s₂ y) ζ) =
      z.val := hz2
    rw [cocharacterEval_add, map_mul, hz2', hx, hz1', map_one,
      Subgroup.mem_center_iff.mp (inv_mem z.2) x]
    group
  obtain ⟨c, hc⟩ := exists_eq_zsmul_of_cocharacterEval_eq_one
    (choiceWithTorus a i' hi').scPreimage_isTorus ⟨n, hn⟩ _ key
  refine ⟨c, -s₁ y, n, by exact_mod_cast hn.ne', ?_⟩
  have hc' : latticeMap right ((n : ℤ) • c) = latticeMap right (s₂ y) +
      latticeMap right (φ (s₁ y)) := by
    rw [← map_add, hc]
    rfl
  rw [smul_sub, ← hP y, ← map_zsmul (latticeMap right) (n : ℤ) c, hc', map_neg, map_neg,
    map_neg]
  abel

/-- **An `s_U` is fixed by its restriction along `right` and its triviality on the subtorus.**
In the situation of `exists_zsmul_sub_eq_of_isInvariantQuotient`, two characters `κ`, `κ'` of
`X_*(U)` that agree on `right_* X_*(T'_sc)` and are trivial on every `m` with
`n m = right_*(φ ν) - left_* ν`, `n ≠ 0` (the last two conditions of `IsSUElement`) are equal. -/
theorem eq_of_isInvariantQuotient_of_saturation [CharZero F] [IsSepClosure F K]
    (a : AlgebraicFundamentalGroup.Choice F G) {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    (left : (choiceWithTorus a i hi).scTorus ⟶ U) (right : (choiceWithTorus a i' hi').scTorus ⟶ U)
    (hq : IsInvariantQuotient F K (choiceWithTorus a i hi).scInclusion
      (choiceWithTorus a i' hi').scInclusion left right)
    (φ : (choiceWithTorus a i hi).scLattice K →+ (choiceWithTorus a i' hi').scLattice K)
    (x : affinePoints a.cover (CommAlgCat.of F K))
    (hx : ∀ ν (w : Kˣ), scTorusPoints F K (choiceWithTorus a i' hi') (cocharacterEval (φ ν) w) =
      x * scTorusPoints F K (choiceWithTorus a i hi) (cocharacterEval ν w) * x⁻¹)
    (κ κ' : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)) →* ℂˣ)
    (hr : ∀ ν', κ (Multiplicative.ofAdd
        (ν' ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right)) =
      κ' (Multiplicative.ofAdd
        (ν' ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right)))
    (hs : ∀ (m : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))
        (ν : (choiceWithTorus a i hi).scLattice K) (n : ℤ), n ≠ 0 →
        n • m = φ ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right -
          ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map left →
        κ (Multiplicative.ofAdd m) = 1)
    (hs' : ∀ (m : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))
        (ν : (choiceWithTorus a i hi).scLattice K) (n : ℤ), n ≠ 0 →
        n • m = φ ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right -
          ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map left →
        κ' (Multiplicative.ofAdd m) = 1) :
    κ = κ' := by
  refine MonoidHom.ext fun y => ?_
  obtain ⟨c, ν, n, hn, h⟩ := exists_zsmul_sub_eq_of_isInvariantQuotient a i hi i' hi' left right
    hq φ x hx (Multiplicative.toAdd y)
  have hy : y = Multiplicative.ofAdd (Multiplicative.toAdd y - latticeMap right c) *
      Multiplicative.ofAdd (latticeMap right c) := by
    rw [← ofAdd_add, sub_add_cancel, ofAdd_toAdd]
  rw [hy, map_mul, map_mul, hs _ ν n hn h, hs' _ ν n hn h, one_mul, one_mul]
  exact hr c

end Saturation

end Langlands.Endoscopy.TransferFactor
