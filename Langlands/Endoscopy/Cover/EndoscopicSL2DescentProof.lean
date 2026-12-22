import Langlands.Endoscopy.Cover.EndoscopicSL2Descent

/-! # Explicit extension and descent maps for the elliptic SL₂ double cover -/

noncomputable section

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 Langlands.GroupTheory

private def complexSigns : ℤˣ ≃* rootsOfUnity 2 ℂ :=
  let f := (Units.map (Int.castRingHom ℂ).toMonoidHom).codRestrict (rootsOfUnity 2 ℂ)
    (fun z => by
      rw [mem_rootsOfUnity']
      change ((z : ℤ) : ℂ) ^ 2 = 1
      rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num)
  MulEquiv.ofBijective f (by
    constructor
    · intro a b h
      have he : ((a : ℤ) : ℂ) = ((b : ℤ) : ℂ) := congrArg
        (fun x : rootsOfUnity 2 ℂ => (x.val : ℂ)) h
      exact Units.ext (Int.cast_injective (α := ℂ) he)
    · intro a
      rcases sq_eq_one_iff.mp ((mem_rootsOfUnity' _ _).mp a.property) with h | h
      · refine ⟨1, Subtype.ext (Units.ext ?_)⟩
        change (((1 : ℤˣ) : ℤ) : ℂ) = (a.val : ℂ)
        rw [h]; norm_num
      · refine ⟨-1, Subtype.ext (Units.ext ?_)⟩
        change (((-1 : ℤˣ) : ℤ) : ℂ) = (a.val : ℂ)
        rw [h]; norm_num)

variable {F : Type} [Field F] [CharZero F] {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d)

/-- Projection and lift sign in the complex sign convention. -/
def coverCoordinates : rootCover d ≃* Torus d × rootsOfUnity 2 ℂ :=
  (rootSplit hl).trans ((MulEquiv.refl _).prodCongr complexSigns)

theorem coordinates_fst (x : rootCover d) :
    (coverCoordinates hl x).1 = rootProjection d x := rootSplit_fst hl x

theorem coordinates_snd (x : rootCover d) :
    (coverCoordinates hl x).2.val = liftSign hl x := rfl

def coverInclusion : rootsOfUnity 2 ℂ →* rootCover d :=
  (coverCoordinates hl).symm.toMonoidHom.comp (MonoidHom.inr _ _)

theorem coordinates_inclusion (a : rootsOfUnity 2 ℂ) :
    coverCoordinates hl (coverInclusion hl a) = (1,a) :=
  (coverCoordinates hl).apply_symm_apply _

theorem sign_inclusion (a : rootsOfUnity 2 ℂ) : liftSign hl (coverInclusion hl a) = a.val := by
  rw [← coordinates_snd, coordinates_inclusion]

theorem projection_inclusion (a : rootsOfUnity 2 ℂ) :
    rootProjection d (coverInclusion hl a) = 1 := by
  rw [← coordinates_fst hl, coordinates_inclusion]

/-- The extension of the norm-one torus by the complex square roots of unity. -/
def coverExtension : GroupExtension (rootsOfUnity 2 ℂ) (rootCover d) (Torus d) where
  inl := coverInclusion hl
  rightHom := rootProjection d
  inl_injective := by
    intro a b e
    apply Subtype.ext
    rw [← sign_inclusion hl a, ← sign_inclusion hl b, e]
  range_inl_eq_ker_rightHom := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      exact projection_inclusion hl a
    · intro h
      refine ⟨(coverCoordinates hl x).2, (coverCoordinates hl).injective ?_⟩
      rw [coordinates_inclusion]
      exact Prod.ext ((coordinates_fst hl x).trans h).symm rfl
  rightHom_surjective := fun z => ⟨rootSection d z, rfl⟩

/-- The induced torus over the norm-one torus with its scalar kernel. -/
def inducedExtension (d : F) [Fact (¬ IsSquare d)] :
    GroupExtension Fˣ (Extension d)ˣ (Torus d) where
  inl := scalarUnits d
  rightHom := hilbertMap d
  inl_injective := by
    intro a b e
    have h := congrArg Units.val e
    rw [scalarUnits_val, scalarUnits_val] at h
    exact Units.ext ((algebraMap F (Extension d)).injective h)
  range_inl_eq_ker_rightHom := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker, hilbertMap_eq_one_iff]
  rightHom_surjective := hilbertMap_surjective

def swapLifts : Pullback (coverExtension hl).rightHom (inducedExtension d).rightHom ≃*
    auxiliaryPullback d where
  toFun p := ⟨p.val.swap, (show rootProjection d p.val.1 = hilbertMap d p.val.2
    from p.property).symm⟩
  invFun p := ⟨p.val.swap, (show hilbertMap d p.val.1 = rootProjection d p.val.2
    from p.property).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem inclusion_eq_kernel (a : rootsOfUnity 2 ℂ) :
    ∃ u, coverInclusion hl a = rootKernel d u := by
  obtain ⟨z,u,h⟩ := rootCover_cases (coverInclusion hl a)
  have he := congrArg (rootProjection d) h
  rw [map_mul, rootProjection_section, rootProjection_kernel, mul_one, projection_inclusion] at he
  rw [he, map_one, one_mul] at h
  exact ⟨u, h.symm⟩

private theorem inverse_sign (a : rootsOfUnity 2 ℂ) : a.val⁻¹ = a.val :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact a.property)

theorem sign_space : antiGenuineSpace (coverExtension hl) (rootsOfUnity 2 ℂ).subtype =
    EllipticSL2.genuineSpace d := by
  ext f
  rw [genuineSpace_iff]
  change (∀ a p, f (coverInclusion hl a * p) = (a.val⁻¹ : ℂˣ).val * f p) ↔ _
  constructor
  · intro h p u
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp
      (show rootKernel d u ∈ (coverExtension hl).inl.range by
        rw [GroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
        exact rootProjection_kernel u)
    change coverInclusion hl a = _ at ha
    rw [mul_comm p, ← ha, h, inverse_sign, ← sign_inclusion hl, ha, liftSign_kernel, mul_comm]
  · intro h a p
    obtain ⟨u, hu⟩ := inclusion_eq_kernel hl a
    rw [inverse_sign, ← sign_inclusion hl, hu, mul_comm _ p, h, liftSign_kernel, mul_comm]

theorem scalar_space (ρ : (Extension d)ˣ →* ℂˣ) :
    antiGenuineSpace (inducedExtension d) (lambdaOne ρ) = auxiliarySpace ρ := by
  ext f
  change (∀ u y, f (scalarUnits d u * y) = ((lambdaOne ρ u)⁻¹ : ℂˣ).val * f y) ↔
    (∀ y u, f (y * scalarUnits d u) = f y * ((lambdaOne ρ u)⁻¹ : ℂˣ).val)
  constructor
  · intro h y u
    rw [mul_comm y, h, mul_comm]
  · intro h u y
    rw [mul_comm _ y, h, mul_comm]

theorem comparing (ρ : (Extension d)ˣ →* ℂˣ) :
    IsComparingCharacter (coverExtension hl) (inducedExtension d)
      (rootsOfUnity 2 ℂ).subtype (lambdaOne ρ)
      ((auxiliaryMu ρ hl).comp (swapLifts hl).toMonoidHom) where
  genuine a := by
    change liftSign hl (coverInclusion hl a) * ρ 1 = a.val
    rw [map_one, mul_one, sign_inclusion]
  auxiliary u := auxiliaryMu_center ρ hl u

theorem coordinates_section (z : Torus d) :
    coverCoordinates hl (rootSection d z) = (z,1) := by
  refine Prod.ext (coordinates_fst hl _) (Subtype.ext ?_)
  rw [coordinates_snd, liftSign_section]
  rfl

theorem coordinates_inv (p : Torus d × rootsOfUnity 2 ℂ) :
    (coverCoordinates hl).symm p = rootSection d p.1 * coverInclusion hl p.2 := by
  apply (coverCoordinates hl).injective
  rw [MulEquiv.apply_symm_apply, map_mul, coordinates_section, coordinates_inclusion]
  simp

section Topology

variable [TopologicalSpace (Extension d)ˣ] {χ : (Extension d)ˣ →* ℂˣ}

omit [CharZero F] in
theorem continuous_rootChi (hχ : IsChi d χ) (hc : Continuous χ) : Continuous (rootChi hχ) := by
  unfold rootChi
  rw [MonoidHom.coe_comp]
  apply Continuous.comp
  · rw [(QuotientGroup.isQuotientMap_mk (scalarNorms d)).continuous_iff]
    exact hc
  · exact continuous_subtype_val.snd

theorem continuous_sign (hχ : IsChi d χ) (hc : Continuous χ) : Continuous (liftSign hl) := by
  rw [← rootChi_comparison hl hχ ((hχ.comparison_iff (inverseRestriction χ)).mpr rfl)]
  have hpr : Continuous (rootProjection d) := continuous_subtype_val.fst
  exact (continuous_rootChi hχ hc).mul (hc.comp (continuous_subtype_val.comp hpr)).inv

omit [CharZero F] [Fact (¬ IsSquare d)] in
theorem continuous_section (d : F) [TopologicalSpace (Extension d)ˣ] :
    Continuous (rootSection d) := by
  have hq := (QuotientGroup.isQuotientMap_mk (scalarNorms d)).continuous
  exact (continuous_id.prodMk (hq.comp continuous_subtype_val)).subtype_mk _

def coverHomeomorph [IsTopologicalGroup (Extension d)ˣ] (hs : Continuous (liftSign hl)) :
    rootCover d ≃ₜ Torus d × rootsOfUnity 2 ℂ where
  toEquiv := (coverCoordinates hl).toEquiv
  continuous_toFun := by
    have hpr : Continuous (rootProjection d) := continuous_subtype_val.fst
    have he : Continuous (fun x => (coverCoordinates hl x).2) :=
      hs.subtype_mk (fun x => (coverCoordinates hl x).2.property)
    have hp : Continuous (fun x => (coverCoordinates hl x).1) := by
      simp_rw [coordinates_fst]
      exact hpr
    exact hp.prodMk he
  continuous_invFun := by
    change Continuous (fun p => (coverCoordinates hl).symm p)
    simp_rw [coordinates_inv]
    have hi : Continuous (coverInclusion hl) := continuous_of_discreteTopology
    exact ((continuous_section d).comp continuous_fst).mul (hi.comp continuous_snd)

def chiGenuine (hχ : IsChi d χ) (hc : Continuous χ) : GenuineCharacter (coverExtension hl).inl :=
  ⟨⟨rootChi hχ, continuous_rootChi hχ hc⟩, by
    intro a
    change rootChi hχ (coverInclusion hl a) = a.val
    obtain ⟨u, hu⟩ := inclusion_eq_kernel hl a
    apply Units.ext
    rw [← sign_inclusion hl, hu, rootChi_kernel, liftSign_kernel]⟩

def muGenuine (hs : Continuous (liftSign hl)) {η : (Extension d)ˣ →* ℂˣ} (hη : Continuous η) :
    GenuineCharacter (pullbackExtension (coverExtension hl) (inducedExtension d).rightHom).inl :=
  ⟨⟨(auxiliaryMu η⁻¹ hl).comp (swapLifts hl).toMonoidHom, by
    exact (hs.comp continuous_subtype_val.fst).mul (hη.comp continuous_subtype_val.snd).inv⟩,
    (comparing hl η⁻¹).genuine⟩

end Topology

theorem splitDescent : SplitDescentStatement := by
  intro F _ _ d _ hl
  refine ⟨coverExtension hl, inducedExtension d, swapLifts hl, rfl, sign_inclusion hl,
    rfl, rfl, fun _ => rfl, sign_space hl, ?_⟩
  intro η μ
  refine ⟨comparing hl η⁻¹, scalar_space _, ?_, ?_⟩
  · exact fun f p => auxiliaryComparison_apply η⁻¹ hl f (swapLifts hl p)
  intro _ _ χ hχ hc
  have hs := continuous_sign hl hχ hc
  exact ⟨⟨coverHomeomorph hl hs, fun x => ⟨coordinates_fst hl x, rfl⟩⟩,
    ⟨chiGenuine hl hχ hc, fun _ => rfl⟩, fun hη => ⟨muGenuine hl hs hη, fun _ => rfl⟩⟩

end Langlands.Endoscopy.Cover.EndoscopicSL2
