import Langlands.Endoscopy.Rigid.SL2FactorStatement
import Langlands.GroupScheme.Torus.NormOneTensorUnits

/-! # Conjugating `δ'` in (5.1): the Kummer class of `x⁻¹ σ(x)` and its sign for `SL₂` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.Topology

universe u

section Conjugation

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K] {W : UExtension F K}
  {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

omit [IsGalois F K] in
theorem smul_mem_center_of_mem {M : Type*} [Group M] [MulDistribMulAction (K ≃ₐ[F] K) M]
    (σ : K ≃ₐ[F] K) {c : M} (hc : c ∈ Subgroup.center M) : σ • c ∈ Subgroup.center M := by
  rw [Subgroup.mem_center_iff] at hc ⊢
  intro h
  have hh := hc (σ⁻¹ • h)
  calc h * σ • c = σ • (σ⁻¹ • h) * σ • c := by rw [smul_inv_smul]
    _ = σ • (σ⁻¹ • h * c) := (smul_mul' _ _ _).symm
    _ = σ • (c * σ⁻¹ • h) := by rw [hh]
    _ = σ • c * h := by rw [smul_mul', smul_inv_smul]

theorem isoPoints_symm_mem_center (t : RigidInnerTwist W G z)
    {c : t.target.affinePoints (CommAlgCat.of F K)} (hc : c ∈ Subgroup.center _) :
    (isoPoints t.iso).symm c ∈ Subgroup.center (G.affinePoints (CommAlgCat.of F K)) := by
  rw [Subgroup.mem_center_iff] at hc ⊢
  intro h
  apply (isoPoints t.iso).injective
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply, hc]

theorem isoPoints_symm_smul_of_mem_center (t : RigidInnerTwist W G z) (σ : K ≃ₐ[F] K)
    {c : t.target.affinePoints (CommAlgCat.of F K)} (hc : c ∈ Subgroup.center _) :
    (isoPoints t.iso).symm (σ • c) = σ • (isoPoints t.iso).symm c := by
  obtain ⟨w, rfl⟩ := W.surjective_proj σ
  have h := t.twist w (W.proj w • (isoPoints t.iso).symm c)
  rw [inv_smul_smul, MulEquiv.apply_symm_apply] at h
  rw [h, (Subgroup.mem_center_iff.mp
    (smul_mem_center_of_mem _ (isoPoints_symm_mem_center t hc))) (t.cocycle.val.val w),
    mul_inv_cancel_right]

/-- The central cochain `σ ↦ ψ⁻¹(x⁻¹ σ(x))` of `x ∈ G'(K)`. -/
def conjCochain (t : RigidInnerTwist W G z) (x : t.target.affinePoints (CommAlgCat.of F K))
    (σ : K ≃ₐ[F] K) : G.affinePoints (CommAlgCat.of F K) :=
  (isoPoints t.iso).symm (x⁻¹ * σ • x)

theorem conjCochain_mem_center (t : RigidInnerTwist W G z)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _) (σ : K ≃ₐ[F] K) :
    conjCochain t x σ ∈ Subgroup.center (G.affinePoints (CommAlgCat.of F K)) :=
  isoPoints_symm_mem_center t (hx σ)

theorem conjCochain_mul (t : RigidInnerTwist W G z)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _) (σ τ : K ≃ₐ[F] K) :
    conjCochain t x (σ * τ) = conjCochain t x σ * σ • conjCochain t x τ := by
  rw [conjCochain, conjCochain, conjCochain, ← isoPoints_symm_smul_of_mem_center t σ (hx τ),
    ← map_mul, smul_mul', smul_inv', mul_smul]
  congr 1
  group

theorem conj_smul (t : RigidInnerTwist W G z) {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _) (w : W.carrier) :
    W.proj w • (isoPoints t.iso).symm x = (t.cocycle.val.val w)⁻¹ * (isoPoints t.iso).symm x *
      t.cocycle.val.val w * conjCochain t x (W.proj w) := by
  have h := t.twist w (W.proj w • (isoPoints t.iso).symm x)
  rw [inv_smul_smul, MulEquiv.apply_symm_apply] at h
  have h2 : (isoPoints t.iso).symm (W.proj w • x) =
      (isoPoints t.iso).symm x * conjCochain t x (W.proj w) := by
    rw [conjCochain, ← map_mul, mul_inv_cancel_left]
  have hc := (Subgroup.mem_center_iff.mp (conjCochain_mem_center t hx (W.proj w)))
    (t.cocycle.val.val w)
  calc W.proj w • (isoPoints t.iso).symm x = (t.cocycle.val.val w)⁻¹ *
        (t.cocycle.val.val w * (W.proj w • (isoPoints t.iso).symm x) *
          (t.cocycle.val.val w)⁻¹) * t.cocycle.val.val w := by group
    _ = (t.cocycle.val.val w)⁻¹ * ((isoPoints t.iso).symm x * conjCochain t x (W.proj w)) *
          t.cocycle.val.val w := by rw [← h, h2]
    _ = _ := by simp only [mul_assoc, ← hc]

/-- A function on `Γ` is locally constant when its pullback to `W` is: `W → Γ` is a continuous
surjection from a compact space onto a Hausdorff space, hence a quotient map. -/
theorem isLocallyConstant_of_comp_proj {X : Type*} (f : (K ≃ₐ[F] K) → X)
    (hf : IsLocallyConstant (f ∘ W.proj)) : IsLocallyConstant f := by
  have : T2Space (K ≃ₐ[F] K) := krullTopology_t2
  have hq : Topology.IsQuotientMap W.proj :=
    Topology.IsQuotientMap.of_surjective_continuous W.surjective_proj W.continuous_proj
  intro s
  rw [← hq.isOpen_preimage]
  exact hf s

/-- `σ ↦ σ • x` is locally constant when the stabilizer of `x` is the stabilizer of an element
`r ∈ K`. -/
theorem isLocallyConstant_smul_of_stabilizer {M : Type*} [MulAction (K ≃ₐ[F] K) M] (x : M) (r : K)
    (hr : ∀ σ : K ≃ₐ[F] K, σ • x = x ↔ σ r = r) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x := by
  have hint : IsIntegral F r := Algebra.IsIntegral.isIntegral r
  have hnear : {τ : K ≃ₐ[F] K | τ • x = x} ∈ 𝓝 1 := by
    refine (krullTopology_mem_nhds_one_iff F K _).mpr
      ⟨IntermediateField.adjoin F {r}, IntermediateField.adjoin.finiteDimensional hint,
        fun τ hτ => ?_⟩
    exact (hr τ).mpr ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ r
      (IntermediateField.mem_adjoin_simple_self F r))
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have hcont : Continuous (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have ht : Filter.Tendsto (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont.tendsto σ
  have he : ∀ᶠ τ in 𝓝 σ, (σ⁻¹ * τ) • x = x := ht hnear
  refine he.mono fun τ hτ => ?_
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (σ • ·) hτ

theorem conjCochain_isLocallyConstant (t : RigidInnerTwist W G z)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x) :
    IsLocallyConstant (conjCochain t x) :=
  hlc.comp fun y => (isoPoints t.iso).symm (x⁻¹ * y)

/-- The stable conjugate `δ'₂ = x δ' x⁻¹` of `δ`, with the conjugating element `ψ⁻¹(x) g`. -/
def conjStable (t : RigidInnerTwist W G z) {δ : RationalPoint K G} (d : StableConjugate t δ)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _)
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x) : StableConjugate t δ where
  point := x * d.point * x⁻¹
  rational σ := by
    have hc := (Subgroup.mem_center_iff.mp (hx σ)) d.point
    rw [smul_mul', smul_mul', smul_inv', d.rational]
    calc σ • x * d.point * (σ • x)⁻¹ = x * (x⁻¹ * σ • x) * d.point * (σ • x)⁻¹ := by group
      _ = x * d.point * (x⁻¹ * σ • x) * (σ • x)⁻¹ := by rw [mul_assoc x, ← hc, ← mul_assoc]
      _ = x * d.point * x⁻¹ := by group
  conj := (isoPoints t.iso).symm x * d.conj
  conj_eq := by
    rw [← d.conj_eq]
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, mul_inv_rev]
    group
  smooth := by
    refine isLocallyConstant_of_comp_proj (W := W) _ ?_
    have hfun : ((fun σ : K ≃ₐ[F] K => σ • ((isoPoints t.iso).symm x * d.conj)) ∘ W.proj) =
        fun w => (t.cocycle.val.val w)⁻¹ * (isoPoints t.iso).symm x * t.cocycle.val.val w *
          conjCochain t x (W.proj w) * W.proj w • d.conj := by
      funext w
      simp only [Function.comp_apply, smul_mul', conj_smul t hx w]
    rw [hfun]
    have hz : IsLocallyConstant t.cocycle.val.val := t.cocycle.property.1
    exact (((hz.inv.mul (IsLocallyConstant.const _)).mul hz).mul
      ((conjCochain_isLocallyConstant t hlc).comp_continuous W.continuous_proj)).mul
      (d.smooth.comp_continuous W.continuous_proj)

theorem conjStable_point (t : RigidInnerTwist W G z) {δ : RationalPoint K G}
    (d : StableConjugate t δ) {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _)
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x) :
    (conjStable t d hx hlc).point = x * d.point * x⁻¹ := rfl

theorem invariantCocycle_conjStable (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (t : RigidInnerTwist W G z) {δ : RationalPoint K G} (d : StableConjugate t δ)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _)
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x) (w : W.carrier) :
    ((invariantCocycle hz hsurj (conjStable t d hx hlc)).val.val w :
        G.affinePoints (CommAlgCat.of F K)) =
      conjCochain t x (W.proj w) * ((invariantCocycle hz hsurj d).val.val w) := by
  change ((isoPoints t.iso).symm x * d.conj)⁻¹ * t.cocycle.val.val w *
      W.proj w • ((isoPoints t.iso).symm x * d.conj) =
    conjCochain t x (W.proj w) * (d.conj⁻¹ * t.cocycle.val.val w * W.proj w • d.conj)
  have he := Subgroup.mem_center_iff.mp (conjCochain_mem_center t hx (W.proj w))
  rw [smul_mul', conj_smul t hx w]
  calc ((isoPoints t.iso).symm x * d.conj)⁻¹ * t.cocycle.val.val w *
        ((t.cocycle.val.val w)⁻¹ * (isoPoints t.iso).symm x * t.cocycle.val.val w *
          conjCochain t x (W.proj w) * W.proj w • d.conj) =
      (d.conj⁻¹ * t.cocycle.val.val w) * conjCochain t x (W.proj w) * W.proj w • d.conj := by
        group
    _ = conjCochain t x (W.proj w) * (d.conj⁻¹ * t.cocycle.val.val w) * W.proj w • d.conj := by
        rw [he]
    _ = _ := by group

omit [IsGalois F K] in
theorem central_mul_aux {M : Type*} [Group M] {e A B C : M} (he : ∀ g, g * e = e * g) :
    e * (A⁻¹ * B * C) = A⁻¹ * (B * e) * C :=
  calc e * (A⁻¹ * B * C) = (e * A⁻¹) * B * C := by group
    _ = (A⁻¹ * e) * B * C := by rw [← he A⁻¹]
    _ = A⁻¹ * (e * B) * C := by group
    _ = A⁻¹ * (B * e) * C := by rw [← he B]

omit [IsGalois F K] in
theorem mem_pointCentralizer_of_mem_center {δ : G.affinePoints (CommAlgCat.of F K)}
    {c : G.affinePoints (CommAlgCat.of F K)} (hc : c ∈ Subgroup.center _) :
    c ∈ pointCentralizer δ :=
  Subgroup.mem_centralizer_iff.mpr fun h _ => Subgroup.mem_center_iff.mp hc h

omit [IsGalois F K] in
/-- The centre of `SL₂(A)` is `μ₂(A)`, so its elements square to `1`; the same holds for every
group scheme isomorphic to `SL₂`. -/
theorem sq_eq_one_of_mem_center_of_iso
    (e : G ≅ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F))
    (A : CommAlgCat.{u} (CommRingCat.of F)) {c : G.affinePoints A}
    (hc : c ∈ Subgroup.center (G.affinePoints A)) : c ^ 2 = 1 := by
  let Φ : G.affinePoints A ≃* Matrix.SpecialLinearGroup (Fin 2) A :=
    (isoPointsEquiv e ((algSpec (CommRingCat.of F)).obj (Opposite.op A))).trans
      (SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) A)
  have hΦ : Φ c ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) A) := by
    rw [Subgroup.mem_center_iff] at hc ⊢
    intro g
    obtain ⟨h, rfl⟩ := Φ.surjective g
    rw [← map_mul, ← map_mul, hc]
  obtain ⟨s, hs, hsc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hΦ
  rw [Fintype.card_fin] at hs
  apply Φ.injective
  rw [map_pow, map_one]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, ← hsc, ← map_pow, hs, map_one,
    Matrix.SpecialLinearGroup.coe_one]

omit [IsGalois F K] in
/-- **The Kummer cocycle is Galois-invariant.** Let `ε` be a cocycle of `Γ` with values in an
abelian group, with `ε(σ)² = 1` and `ε(σ) = 1` exactly when `σ(r) = r`, where `σ(r) = ±r` for
all `σ`. Then every value of `ε` is fixed by `Γ`. -/
theorem smul_eq_of_kummer {S : Type*} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
    (ε : (K ≃ₐ[F] K) → S) (hε : ∀ σ τ, ε (σ * τ) = ε σ * σ • ε τ) (r : K)
    (hr : ∀ σ : K ≃ₐ[F] K, σ r = r ∨ σ r = -r) (h1 : ∀ σ, ε σ = 1 ↔ σ r = r)
    (hsq : ∀ σ, ε σ ^ 2 = 1) (σ τ : K ≃ₐ[F] K) : τ • ε σ = ε σ := by
  by_cases hσ : σ r = r
  · rw [(h1 σ).2 hσ, smul_one]
  have hσ' : σ r = -r := (hr σ).resolve_left hσ
  have hσi : σ⁻¹ r = -r := by
    have h : σ⁻¹ (σ r) = σ⁻¹ (-r) := by rw [hσ']
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, map_neg] at h
    linear_combination h
  by_cases hτ : τ r = r
  · have h2 : ε (σ⁻¹ * τ * σ) = 1 := (h1 _).2 (by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ', map_neg, hτ, map_neg, hσi, neg_neg])
    have h3 := hε σ (σ⁻¹ * τ * σ)
    rw [h2, smul_one, mul_one, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, hε,
      (h1 τ).2 hτ, one_mul] at h3
    exact h3
  · have hτ' : τ r = -r := (hr τ).resolve_left hτ
    have h2 : ε (τ * σ) = 1 := (h1 _).2 (by rw [AlgEquiv.mul_apply, hσ', map_neg, hτ', neg_neg])
    have h3 : ε (σ⁻¹ * τ) = 1 := (h1 _).2 (by
      rw [AlgEquiv.mul_apply, hτ', map_neg, hσi, neg_neg])
    have h4 := hε σ (σ⁻¹ * τ)
    rw [h3, smul_one, mul_one, mul_inv_cancel_left] at h4
    rw [hε, h4] at h2
    have h5 : ε σ * ε σ = 1 := by rw [← pow_two, hsq]
    calc τ • ε σ = ε σ * (ε σ * τ • ε σ) := by rw [← mul_assoc, h5, one_mul]
      _ = ε σ := by rw [h2, mul_one]

section Torus

variable {S : Type*} [CommGroup S] [MulDistribMulAction (K ≃ₐ[F] K) S] {ZS : Subgroup S}
  {δ : RationalPoint K G} (κ : S →* ↥(pointCentralizer δ.val)) (hκ : Function.Bijective κ)
  (hκσ : ∀ (σ : K ≃ₐ[F] K) (s : S), κ (σ • s) = σ • κ s)

/-- The value `κ⁻¹(ψ⁻¹(x⁻¹ σ(x)))` in the torus `S(K)`. -/
def conjTorusValue (t : RigidInnerTwist W G z) {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _) (σ : K ≃ₐ[F] K) : S :=
  (MulEquiv.ofBijective κ hκ).symm
    ⟨conjCochain t x σ, mem_pointCentralizer_of_mem_center (conjCochain_mem_center t hx σ)⟩

omit [MulDistribMulAction (K ≃ₐ[F] K) S] in
theorem κ_conjTorusValue (t : RigidInnerTwist W G z)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _) (σ : K ≃ₐ[F] K) :
    ((κ (conjTorusValue κ hκ t hx σ) : ↥(pointCentralizer δ.val)) :
      G.affinePoints (CommAlgCat.of F K)) = conjCochain t x σ := by
  rw [conjTorusValue]
  exact congrArg Subtype.val (MulEquiv.ofBijective_apply_symm_apply κ hκ)

include hκσ in
theorem conjTorusValue_mul (t : RigidInnerTwist W G z)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _) (σ τ : K ≃ₐ[F] K) :
    conjTorusValue κ hκ t hx (σ * τ) =
      conjTorusValue κ hκ t hx σ * σ • conjTorusValue κ hκ t hx τ := by
  apply hκ.1
  apply Subtype.ext
  rw [map_mul, hκσ, κ_conjTorusValue]
  change conjCochain t x (σ * τ) = (κ (conjTorusValue κ hκ t hx σ) : G.affinePoints _) *
    σ • (κ (conjTorusValue κ hκ t hx τ) : G.affinePoints _)
  rw [κ_conjTorusValue, κ_conjTorusValue, conjCochain_mul t hx]

/-- The Galois cocycle `σ ↦ κ⁻¹(ψ⁻¹(x⁻¹ σ(x)))` in `S(K)`. -/
def conjTorusCocycle (t : RigidInnerTwist W G z) {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _) : Cocycle (K ≃ₐ[F] K) S :=
  ⟨conjTorusValue κ hκ t hx, conjTorusValue_mul κ hκ hκσ t hx⟩

omit [MulDistribMulAction (K ≃ₐ[F] K) S] in
theorem conjTorusValue_isLocallyConstant (t : RigidInnerTwist W G z)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _)
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x) :
    IsLocallyConstant (conjTorusValue κ hκ t hx) := by
  have h : IsLocallyConstant fun σ : K ≃ₐ[F] K => (⟨conjCochain t x σ,
      mem_pointCentralizer_of_mem_center (conjCochain_mem_center t hx σ)⟩ :
        ↥(pointCentralizer δ.val)) :=
    IsLocallyConstant.desc _ Subtype.val (conjCochain_isLocallyConstant t hlc)
      Subtype.val_injective
  exact h.comp _

/-- The inflation to `W` of the cocycle `σ ↦ κ⁻¹(ψ⁻¹(x⁻¹ σ(x)))`, a rigid cocycle. -/
def conjRigidCocycle (t : RigidInnerTwist W G z) {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _)
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x) : RigidCocycle W S ZS :=
  ⟨inflateCocycle W (conjTorusCocycle κ hκ hκσ t hx),
    isRigidCocycle_inflateCocycle W _ (conjTorusValue_isLocallyConstant κ hκ t hx hlc)⟩

theorem conjRigidCocycle_apply (t : RigidInnerTwist W G z)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _)
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x) (w : W.carrier) :
    (conjRigidCocycle (ZS := ZS) κ hκ hκσ t hx hlc).val.val w =
      conjTorusValue κ hκ t hx (W.proj w) := rfl

/-- Replacing `g` by `ψ⁻¹(x) g` multiplies the class `c` with `κ_* c = inv(δ, δ')` by the class
of the cocycle `σ ↦ κ⁻¹(ψ⁻¹(x⁻¹ σ(x)))`. -/
theorem map_mul_conjRigidCocycle (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (t : RigidInnerTwist W G z) (d : StableConjugate t δ)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _)
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x)
    (hκZ : ∀ s ∈ ZS, κ s ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δ.val))
    (c : RigidH1 W S ZS) (hc : RigidH1.map W κ hκσ hκZ c = invariant hz hsurj d) :
    RigidH1.map W κ hκσ hκZ (c * RigidH1.mk W (conjRigidCocycle κ hκ hκσ t hx hlc)) =
      invariant hz hsurj (conjStable t d hx hlc) := by
  induction c using Quotient.inductionOn with
  | h c₀ =>
  obtain ⟨a, ha⟩ := Quotient.exact hc
  refine Quotient.sound ⟨a, fun w => Subtype.ext ?_⟩
  have haw := congrArg Subtype.val (ha w)
  change ((invariantCocycle hz hsurj (conjStable t d hx hlc)).val.val w :
      G.affinePoints (CommAlgCat.of F K)) =
    ((a⁻¹ * κ (c₀.val.val w * conjTorusValue κ hκ t hx (W.proj w)) * W.proj w • a :
      ↥(pointCentralizer δ.val)) : G.affinePoints (CommAlgCat.of F K))
  rw [invariantCocycle_conjStable, haw]
  change conjCochain t x (W.proj w) * ((a⁻¹ * κ (c₀.val.val w) * W.proj w • a :
      ↥(pointCentralizer δ.val)) : G.affinePoints (CommAlgCat.of F K)) = _
  rw [map_mul]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, κ_conjTorusValue]
  exact central_mul_aux (Subgroup.mem_center_iff.mp (conjCochain_mem_center t hx (W.proj w)))

omit [MulDistribMulAction (K ≃ₐ[F] K) S] in
theorem conjTorusValue_eq_one_iff (t : RigidInnerTwist W G z)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _) (σ : K ≃ₐ[F] K) :
    conjTorusValue κ hκ t hx σ = 1 ↔ σ • x = x := by
  rw [conjTorusValue, MulEquiv.map_eq_one_iff, Subtype.ext_iff, OneMemClass.coe_one]
  change (isoPoints t.iso).symm (x⁻¹ * σ • x) = 1 ↔ _
  rw [MulEquiv.map_eq_one_iff, inv_mul_eq_one, eq_comm]

omit [MulDistribMulAction (K ≃ₐ[F] K) S] in
/-- For `G ≅ SL₂`, the values of `σ ↦ κ⁻¹(ψ⁻¹(x⁻¹ σ(x)))` square to `1`. -/
theorem conjTorusValue_sq (e : G ≅ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F))
    (t : RigidInnerTwist W G z) {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _) (σ : K ≃ₐ[F] K) :
    conjTorusValue κ hκ t hx σ ^ 2 = 1 := by
  apply hκ.1
  rw [map_pow, map_one]
  apply Subtype.ext
  rw [SubgroupClass.coe_pow, κ_conjTorusValue, OneMemClass.coe_one]
  exact sq_eq_one_of_mem_center_of_iso e _ (conjCochain_mem_center t hx σ)

/-- The class of `σ ↦ κ⁻¹(ψ⁻¹(x⁻¹ σ(x)))` is trivial exactly when this cocycle is a coboundary
of `Γ` in `S(K)`. -/
theorem conjRigidCocycle_mk_eq_one_iff (t : RigidInnerTwist W G z)
    {x : t.target.affinePoints (CommAlgCat.of F K)}
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _)
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x) :
    RigidH1.mk W (conjRigidCocycle (ZS := ZS) κ hκ hκσ t hx hlc) = 1 ↔
      ∃ y : S, ∀ σ, conjTorusValue κ hκ t hx σ = y⁻¹ * σ • y := by
  change RigidH1.mk W _ = RigidH1.mk W (rigidOne W ZS) ↔ _
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Quotient.exact h
    refine ⟨b⁻¹, fun σ => ?_⟩
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    have hw : (1 : S) = b⁻¹ * conjTorusValue κ hκ t hx (W.proj w) * W.proj w • b := hb w
    rw [inv_inv, smul_inv']
    calc conjTorusValue κ hκ t hx (W.proj w) =
          b * (b⁻¹ * conjTorusValue κ hκ t hx (W.proj w) * W.proj w • b) * (W.proj w • b)⁻¹ := by
            group
      _ = b * (W.proj w • b)⁻¹ := by rw [← hw, mul_one]
  · rintro ⟨y, hy⟩
    refine Quotient.sound ⟨y⁻¹, fun w => ?_⟩
    change (1 : S) = y⁻¹⁻¹ * conjTorusValue κ hκ t hx (W.proj w) * W.proj w • y⁻¹
    rw [hy, inv_inv, smul_inv', mul_inv_cancel_left, mul_inv_cancel]

end Torus

end Conjugation

section Torus

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
  {W : UExtension F K}

/-- The pairing of a product is the product of the pairings, by additivity of `ι`. -/
theorem torusPairing_mul {iotaT : TorusFamily W} (hadd : ∀ (X : TorusObject F) (hX : X.IsValid K)
      (a b : YbarPlusTor (K := K) X.q), iotaT X hX (a + b) = iotaT X hX a * iotaT X hX b)
    (X : TorusObject F) (hX : X.IsValid K) (c k : SchemeRigidH1 W X.z)
    (s : TorusDualPlus (K := K) X) :
    torusPairing iotaT X hX (c * k) s = torusPairing iotaT X hX c s * torusPairing iotaT X hX k s := by
  have h : (iotaT X hX).symm (c * k) = (iotaT X hX).symm c + (iotaT X hX).symm k := by
    apply (iotaT X hX).injective
    rw [hadd, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [torusPairing, torusPairing, torusPairing, h, Submodule.coe_add, ofAdd_add, map_mul]

omit [IsSepClosure F K] in
/-- An additive `ι` sends `0` to the trivial class. -/
theorem torusFamily_zero {iotaT : TorusFamily W} (hadd : ∀ (X : TorusObject F) (hX : X.IsValid K)
      (a b : YbarPlusTor (K := K) X.q), iotaT X hX (a + b) = iotaT X hX a * iotaT X hX b)
    (X : TorusObject F) (hX : X.IsValid K) : iotaT X hX 0 = 1 := by
  have h := hadd X hX 0 0
  rw [add_zero] at h
  rw [← mul_left_cancel_iff (a := iotaT X hX 0), mul_one]
  exact h.symm

/-- The pairing of the trivial class is `1`. -/
theorem torusPairing_one {iotaT : TorusFamily W} (hadd : ∀ (X : TorusObject F) (hX : X.IsValid K)
      (a b : YbarPlusTor (K := K) X.q), iotaT X hX (a + b) = iotaT X hX a * iotaT X hX b)
    (X : TorusObject F) (hX : X.IsValid K) (s : TorusDualPlus (K := K) X) :
    torusPairing iotaT X hX 1 s = 1 := by
  have h0 : (iotaT X hX).symm 1 = 0 :=
    (Equiv.symm_apply_eq _).2 (torusFamily_zero hadd X hX).symm
  rw [torusPairing, h0, ZeroMemClass.coe_zero, ofAdd_zero, map_one]

end Torus

section Factor

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
  {W : UExtension F K}

/-- Conjugating `δ'` by `x` keeps every datum of (5.1) except the conjugating element `g`, which
becomes `ψ⁻¹(x) g`, the class `c`, which is multiplied by the class of
`σ ↦ κ⁻¹(ψ⁻¹(x⁻¹ σ(x)))`, and the pairing term, which is multiplied by the pairing of that
class. -/
theorem isRigidFactorTerms_conj (iotaT : TorusFamily W)
    (hadd : ∀ (X : TorusObject F) (hX : X.IsValid K) (a b : YbarPlusTor (K := K) X.q),
      iotaT X hX (a + b) = iotaT X hX a * iotaT X hX b)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (s : ReductiveDualPlus hXH) (t : RigidInnerTwist W XG.G XG.z)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints XH.G (CommAlgCat.of F F)) (δ' δ'₂ : t.target.affinePoints (CommAlgCat.of F F))
    (x : t.target.affinePoints (CommAlgCat.of F K))
    (hx : ∀ σ : K ≃ₐ[F] K, x⁻¹ * σ • x ∈ Subgroup.center _)
    (hlc : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x)
    (hδ : t.target.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ'₂ =
      x * t.target.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ' * x⁻¹)
    (a : ℂ) (b : ℂˣ) (h : IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b) :
    ∃ (δK : RationalPoint K XG.G) (XS : TorusObject F) (hXS : XS.IsValid K) (ζS : XS.Z ≅ XG.Z)
      (iS : XS.S.toGrp ⟶ XG.G) (TH : CommGroupScheme (Spec (CommRingCat.of F)))
      (iH : TH.toGrp ⟶ XH.G) (f : TH ⟶ XS.S)
      (κ : affinePoints XS.S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δK.val))
      (hκ : Function.Bijective κ)
      (hκσ : ∀ (σ : K ≃ₐ[F] K) (y : affinePoints XS.S.toGrp (CommAlgCat.of F K)),
        κ (σ • y) = σ • κ y)
      (jbar : XS.Sbar.toGrp ⟶ XH.Gbar) (sS : TorusDualPlus (K := K) XS),
      IsMaximalTorus iS ∧ IsMaximalTorus iH ∧ IsIso f ∧
      IsAdmissibleEmbedding dG dH ℓ iS iH f ∧
      XS.z ≫ iS = ζS.hom ≫ XG.z ∧
      (∀ y, (κ y : XG.G.affinePoints (CommAlgCat.of F K)) =
        affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) y) ∧
      CommGroupScheme.groupHom (f ≫ XS.q) ≫ jbar = iH ≫ XH.q ∧
      IsTransportedRefinement hXH s XS jbar sS ∧
      IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ'₂ a
        (b * torusPairing iotaT XS hXS (RigidH1.mk W (conjRigidCocycle
          (ZS := pointSubgroup K XS.z) κ hκ hκσ t hx hlc)) sS) := by
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar, sS, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  refine ⟨δK, XS, hXS, ζS, iS, TH, iH, f, κ, h10, hκσ, jbar, sS, h3, h4, h5, h6, h7, h11, h13,
    h14, δ, δK, conjStable t d hx hlc, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ,
    c * RigidH1.mk W (conjRigidCocycle κ h10 hκσ t hx hlc), jbar, sS, h1, ?_, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, ?_, h13, h14, h15, ?_⟩
  · rw [conjStable_point, h2, hδ]
  · exact map_mul_conjRigidCocycle κ h10 hκσ hXG.central hsurj t d hx hlc hκZ c h12
  · rw [torusPairing_mul hadd, h16]

end Factor

section Sign

open Langlands.Algebra Langlands.GroupScheme.WeilGm
open Langlands.ClassFieldTheory.Global.TensorUnitShapiro
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F K E : Type u} [Field F] [Field K] [Field E] [Algebra F K] [Algebra F E]
  [FiniteDimensional F E] {T : GroupScheme (Spec (CommRingCat.of F))}

/-- The embedding `T(K) → (E ⊗_F K)ˣ` of the points of a torus `T ≅ E¹`. -/
def normOnePointMap (e : T ≅ normOne (CommRingCat.of F) E) :
    T.affinePoints (CommAlgCat.of F K) →* (E ⊗[F] K)ˣ :=
  (normOneUnitMap (CommAlgCat.of F K)).comp (T.affinePointsTarget e.hom (CommAlgCat.of F K))

theorem normOnePointMap_injective (e : T ≅ normOne (CommRingCat.of F) E) :
    Function.Injective (normOnePointMap (K := K) e) := by
  intro y y' h
  have h' := normOneUnitMap_injective _ h
  have h'' := congrArg (fun p => (normOne (CommRingCat.of F) E).affinePointsTarget e.inv
    (CommAlgCat.of F K) p) h'
  simp only [affinePointsTarget_apply, Category.assoc] at h''
  change y ≫ (e.hom ≫ e.inv).hom.hom = y' ≫ (e.hom ≫ e.inv).hom.hom at h''
  rw [e.hom_inv_id] at h''
  change y ≫ 𝟙 _ = y' ≫ 𝟙 _ at h''
  rwa [Category.comp_id, Category.comp_id] at h''

theorem normOnePointMap_smul (e : T ≅ normOne (CommRingCat.of F) E) (σ : K ≃ₐ[F] K)
    (y : T.affinePoints (CommAlgCat.of F K)) :
    normOnePointMap e (σ • y) = tensorAction F E K σ (normOnePointMap e y) := by
  rw [normOnePointMap, MonoidHom.comp_apply, affinePointsTarget_smul, normOneUnitMap_smul]
  rfl

theorem exists_normOnePointMap_eq (e : T ≅ normOne (CommRingCat.of F) E) (s : (E ⊗[F] K)ˣ)
    (hs : tensorNormUnits F E K s = 1) : ∃ y, normOnePointMap e y = s := by
  obtain ⟨p, hp⟩ := exists_normOneUnitMap_eq (CommAlgCat.of F K) s hs
  refine ⟨(normOne (CommRingCat.of F) E).affinePointsTarget e.inv (CommAlgCat.of F K) p, ?_⟩
  rw [normOnePointMap, MonoidHom.comp_apply, ← hp]
  congr 1
  simp only [affinePointsTarget_apply, Category.assoc]
  change p ≫ (e.inv ≫ e.hom).hom.hom = p
  rw [e.inv_hom_id]
  exact Category.comp_id p

omit [Field E] [Algebra F E] [FiniteDimensional F E] in
/-- A square root `r` of an element of `F` satisfies `σ(r) = ±r`. -/
theorem apply_eq_or_eq_neg_of_sq (a : F) (r : K) (hr : r ^ 2 = algebraMap F K a)
    (σ : K ≃ₐ[F] K) : σ r = r ∨ σ r = -r := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hr, AlgEquiv.commutes]

/-- **The Kummer cocycle in `E¹`.** Let `ε` be a cocycle of `Γ` in `T(K)`, `T ≅ E¹`, with
`ε(σ)² = 1` and `ε(σ) = 1` exactly when `σ(ρ) = ρ`, where `ρ² ∈ F^×`. Then, in `(E ⊗_F K)ˣ`,
`ε(σ) = (1 ⊗ ρ) · σ(1 ⊗ ρ)⁻¹`. -/
theorem normOnePointMap_kummer [IsGalois F K] (e : T ≅ normOne (CommRingCat.of F) E)
    (ε : (K ≃ₐ[F] K) → T.affinePoints (CommAlgCat.of F K))
    (hε : ∀ σ τ, ε (σ * τ) = ε σ * σ • ε τ) (a : Fˣ) (ρ : Kˣ)
    (hρ : ρ ^ 2 = Units.map (algebraMap F K).toMonoidHom a)
    (h1 : ∀ σ, ε σ = 1 ↔ σ (ρ : K) = ρ) (hsq : ∀ σ, ε σ ^ 2 = 1) (σ : K ≃ₐ[F] K) :
    normOnePointMap e (ε σ) =
      rightTensorUnit ρ * (tensorAction F E K σ (rightTensorUnit ρ))⁻¹ := by
  have hρ' : (ρ : K) ^ 2 = algebraMap F K a := by
    have h := congrArg Units.val hρ
    rwa [Units.val_pow_eq_pow_val] at h
  have hr := apply_eq_or_eq_neg_of_sq (a : F) (ρ : K) hρ'
  rw [tensorAction_rightTensorUnit]
  by_cases hσ : σ (ρ : K) = ρ
  · have hu : Units.map σ.toMonoidHom ρ = ρ := Units.ext hσ
    rw [(h1 σ).2 hσ, map_one, hu, mul_inv_cancel]
  · have hu : Units.map σ.toMonoidHom ρ = -ρ := Units.ext ((hr σ).resolve_left hσ)
    have hneg : rightTensorUnit (F := F) (B := E) (-1 : Kˣ) = -1 := by
      apply Units.ext
      simp [rightTensorUnit]
    rw [hu, ← neg_one_mul, map_mul, hneg, mul_inv_rev, mul_inv_cancel_left, inv_neg_one]
    refine eq_neg_one_of_fixed _ (fun τ => ?_) ?_ ?_
    · rw [← normOnePointMap_smul, smul_eq_of_kummer ε hε (ρ : K) hr h1 hsq σ τ]
    · rw [← map_pow, hsq, map_one]
    · rw [← map_one (normOnePointMap (K := K) e)]
      exact fun h => hσ ((h1 σ).1 (normOnePointMap_injective e h))

/-- **Kummer classes in `E¹`, norm case.** If `a ∈ N(E^×)`, the Kummer cocycle `ε` of a square
root of `a` is a coboundary in `T(K)`. -/
theorem exists_coboundary_of_mem_range_norm [IsGalois F K] (hE : Module.finrank F E = 2)
    (e : T ≅ normOne (CommRingCat.of F) E)
    (ε : (K ≃ₐ[F] K) → T.affinePoints (CommAlgCat.of F K))
    (hε : ∀ σ τ, ε (σ * τ) = ε σ * σ • ε τ) (a : Fˣ) (ρ : Kˣ)
    (hρ : ρ ^ 2 = Units.map (algebraMap F K).toMonoidHom a)
    (h1 : ∀ σ, ε σ = 1 ↔ σ (ρ : K) = ρ) (hsq : ∀ σ, ε σ ^ 2 = 1)
    (ha : a ∈ (Units.map (Algebra.norm F : E →* F)).range) :
    ∃ y : T.affinePoints (CommAlgCat.of F K), ∀ σ, ε σ = y⁻¹ * σ • y := by
  obtain ⟨s, hs, hσ⟩ := exists_kummer_coboundary hE a ρ hρ ha
  obtain ⟨y, hy⟩ := exists_normOnePointMap_eq e s hs
  refine ⟨y, fun σ => normOnePointMap_injective e ?_⟩
  rw [normOnePointMap_kummer e ε hε a ρ hρ h1 hsq σ, hσ, map_mul, map_inv, normOnePointMap_smul,
    hy]

/-- **Kummer classes in `E¹`, converse.** If the Kummer cocycle `ε` of a square root of `a` is a
coboundary in `T(K)`, then `a ∈ N(E^×)`. -/
theorem mem_range_norm_of_coboundary [IsGalois F K] (hE : Module.finrank F E = 2)
    (e : T ≅ normOne (CommRingCat.of F) E)
    (ε : (K ≃ₐ[F] K) → T.affinePoints (CommAlgCat.of F K))
    (hε : ∀ σ τ, ε (σ * τ) = ε σ * σ • ε τ) (a : Fˣ) (ρ : Kˣ)
    (hρ : ρ ^ 2 = Units.map (algebraMap F K).toMonoidHom a)
    (h1 : ∀ σ, ε σ = 1 ↔ σ (ρ : K) = ρ) (hsq : ∀ σ, ε σ ^ 2 = 1)
    (y : T.affinePoints (CommAlgCat.of F K)) (hy : ∀ σ, ε σ = y⁻¹ * σ • y) :
    a ∈ (Units.map (Algebra.norm F : E →* F)).range :=
  mem_range_norm_of_kummer_coboundary hE a ρ hρ (normOnePointMap e y)
    (by exact tensorNormUnits_normOneUnitMap (B := E) (CommAlgCat.of F K) _) fun σ => by
      rw [← normOnePointMap_kummer e ε hε a ρ hρ h1 hsq σ, hy σ, map_mul, map_inv,
        normOnePointMap_smul]

end Sign

end Langlands.Endoscopy.Rigid
