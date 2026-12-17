import Langlands.Endoscopy.SimultaneousTransfer.Inversion
import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceProof

/-! # Weil subgroups for the split torus twisted by inversion -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion

open KazhdanPatterson LocalClassField Weil.Local

/-- Characters fixed by inversion, including the trivial character. -/
abbrev QuadraticChar (G : Type) [Group G] [TopologicalSpace G] :=
  {χ : G →ₜ* ℂˣ // ∀ x, χ x ^ 2 = 1}

section SquareClasses

variable {F : Type} [Field F] [TopologicalSpace F]

private def descend (χ : QuadraticChar Fˣ) : Datum F :=
  let f := QuotientGroup.lift (powMonoidHom (α := Fˣ) 2).range χ.val.toMonoidHom (by
    rintro _ ⟨x, rfl⟩
    change χ.val (x ^ 2) = 1
    rw [map_pow, χ.property])
  { toFun := fun a => (f a.toMul : ℂ)
    map_zero_eq_one' := by change (f 1 : ℂ) = 1; rw [map_one, Units.val_one]
    map_add_eq_mul' := fun a b => by
      change (f (a.toMul * b.toMul) : ℂ) = _
      rw [map_mul, Units.val_mul] }

omit [TopologicalSpace F] in
theorem factor_mul (χ : Datum F) (x y : Fˣ) :
    factor χ (x * y) = factor χ x * factor χ y :=
  χ.map_add_eq_mul (cls x) (cls y)

omit [TopologicalSpace F] in
theorem factor_square (χ : Datum F) (x : Fˣ) : factor χ (x ^ 2) = 1 := by
  have h : cls (x ^ 2) = 0 :=
    congrArg Additive.ofMul ((QuotientGroup.eq_one_iff (x ^ 2)).mpr ⟨x, rfl⟩)
  rw [factor, h, χ.map_zero_eq_one]

omit [TopologicalSpace F] in
private def pullbackFactor (χ : Datum F) : Fˣ →* ℂˣ where
  toFun x :=
    let h : factor χ x * factor χ x = 1 := by
      rw [← factor_mul, ← sq, factor_square]
    ⟨factor χ x, factor χ x, h, h⟩
  map_one' := Units.ext χ.map_zero_eq_one
  map_mul' x y := Units.ext (factor_mul χ x y)

variable (F) [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F]

private theorem continuous_pullback (χ : Datum F) : Continuous (pullbackFactor χ) := by
  have hopen := (LocalField.powerMapProperties_units_field F (by decide : 2 ≠ 0)).2
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : IsOpenMap (fun y : Fˣ => x * y ^ 2) := (isOpenMap_mul_left x).comp hopen
  apply (continuousAt_const (y := pullbackFactor χ x)).congr
  filter_upwards [h.isOpen_range.mem_nhds (show x ∈ Set.range (fun y : Fˣ => x * y ^ 2)
    from ⟨1, by simp⟩)] with y hy
  obtain ⟨z, rfl⟩ := hy
  apply Units.ext
  change factor χ x = factor χ (x * z ^ 2)
  rw [factor_mul, factor_square, mul_one]

/-- Descent of continuous quadratic characters to square classes. -/
def squareClassEquiv : QuadraticChar Fˣ ≃ Datum F where
  toFun := descend
  invFun χ := ⟨⟨pullbackFactor χ, continuous_pullback F χ⟩, fun x => by
    change pullbackFactor χ x ^ 2 = 1
    rw [← map_pow]
    exact Units.ext (factor_square χ x)⟩
  left_inv χ := Subtype.ext (ContinuousMonoidHom.ext fun _ => Units.ext rfl)
  right_inv χ := by
    apply AddChar.ext
    intro a
    have h : cls (rep a) = a := congrArg Additive.ofMul (Quadratic.rep_spec a.toMul)
    rw [← h]
    rfl

end SquareClasses

section Graph

variable (W : Type) [Group W] [TopologicalSpace W]

/-- Subgroups with trivial dual kernel and a topological inverse to the projection,
fixed pointwise by inversion on the first factor. -/
def Graph := {H : Subgroup (ℂˣ × W) //
  IsHomeomorph (fun h : H => h.val.2) ∧ ∀ h : H, h.val.1⁻¹ = h.val.1}

/-- The endoscopic subgroup associated to a quadratic Weil character. -/
def graph (g : QuadraticChar W) : Graph W :=
  let H : Subgroup (ℂˣ × W) :=
    { carrier := {x | x.1 = g.val x.2}
      one_mem' := (map_one g.val).symm
      mul_mem' := by
        intro x y (hx : x.1 = g.val x.2) (hy : y.1 = g.val y.2)
        change x.1 * y.1 = g.val (x.2 * y.2)
        rw [hx, hy, map_mul]
      inv_mem' := by
        intro x (hx : x.1 = g.val x.2)
        change x.1⁻¹ = g.val x.2⁻¹
        rw [hx, map_inv] }
  let e : H ≃ₜ W :=
    { toFun := fun x => x.val.2
      invFun := fun w => ⟨(g.val w, w), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext (Eq.symm x.property) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (g.val.continuous.prodMk continuous_id).subtype_mk _ }
  ⟨H, e.isHomeomorph, fun x => by
    rw [show x.val.1 = g.val x.val.2 from x.property]
    exact inv_eq_of_mul_eq_one_right (by rw [← sq, g.property])⟩

theorem graph_mem (g : QuadraticChar W) (z : ℂˣ) (w : W) :
    (z, w) ∈ (graph W g).val ↔ z = g.val w := Iff.rfl

/-- Projection to the Weil group determines the subgroup by its first coordinate. -/
def graphEquiv : QuadraticChar W ≃ Graph W := by
  refine Equiv.ofBijective (graph W) ⟨?_, ?_⟩
  · intro g h e
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro w
    apply (graph_mem W h _ w).mp
    rw [← e]
    exact (graph_mem W g _ w).mpr rfl
  · intro H
    let e := H.property.1.homeomorph (fun x : H.val => x.val.2)
    have he (w : W) : (e.symm w).val.2 = w := e.apply_symm_apply w
    let f : W →ₜ* ℂˣ :=
      { toFun := fun w => (e.symm w).val.1
        map_one' := by
          have h : e.symm 1 = 1 := e.injective (he 1)
          rw [h]; rfl
        map_mul' := fun a b => by
          have h : e.symm (a * b) = e.symm a * e.symm b := by
            apply e.injective
            change (e.symm (a * b)).val.2 = (e.symm a).val.2 * (e.symm b).val.2
            rw [he, he, he]
          rw [h]; rfl
        continuous_toFun :=
          continuous_fst.comp (continuous_subtype_val.comp e.symm.continuous) }
    have hf (w : W) : f w ^ 2 = 1 := by
      rw [sq]
      exact (inv_eq_iff_mul_eq_one.mp (H.property.2 (e.symm w)))
    refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
    apply Subgroup.ext
    rintro ⟨z,w⟩
    rw [graph_mem]
    change z = (e.symm w).val.1 ↔ _
    constructor
    · intro h
      rw [show (z, w) = (e.symm w).val from Prod.ext h (he w).symm]
      exact (e.symm w).property
    · intro h
      exact congrArg (fun x : H.val => x.val.1) (e.symm_apply_apply ⟨(z,w), h⟩).symm

theorem graph_closed (H : Graph W) : IsClosed (H.val : Set (ℂˣ × W)) := by
  obtain ⟨g, rfl⟩ := (graphEquiv W).surjective H
  exact isClosed_eq continuous_fst (g.val.continuous.comp continuous_snd)

end Graph

section Weil

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- The unique geometric reciprocity isomorphism on the Weil abelianization. -/
def geometric :
    WeilReciprocityCandidate F.canonicalTopologicalData (localResidueDegree F) :=
  (geometricWeilReciprocityExistenceUniqueness p F F.canonicalTopologicalData).exists.choose

theorem geometric_spec :
    GeometricWeilReciprocityRelation F F.canonicalTopologicalData (geometric F) :=
  (geometricWeilReciprocityExistenceUniqueness p F F.canonicalTopologicalData).exists.choose_spec

/-- The canonical map from the Weil group to the units of the field. -/
def weilToUnits (w : localWeilGroup F) : F.Carrierˣ :=
  geometric F (WeilQuotients.projection (localResidueDegree F) w)

theorem weilToUnits_surjective : Function.Surjective (weilToUnits F) :=
  (geometric F).surjective.comp QuotientGroup.mk_surjective

private def transport :
    (localWeilGroup F →ₜ* ℂˣ) ≃ (F.Carrierˣ →ₜ* ℂˣ) :=
  weilCandidateCharacterEquiv F.canonicalTopologicalData (localResidueDegree F) (geometric F)

private theorem transport_apply (g : localWeilGroup F →ₜ* ℂˣ) (w : localWeilGroup F) :
    transport F g (weilToUnits F w) = g w := by
  change abelianizationLift g ((geometric F).symm
    (geometric F (WeilQuotients.projection (localResidueDegree F) w))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

private def quadraticTransport :
    QuadraticChar (localWeilGroup F) ≃ QuadraticChar F.Carrierˣ :=
  (transport F).subtypeEquiv fun g => by
    constructor
    · intro hg x
      obtain ⟨w, rfl⟩ := weilToUnits_surjective F x
      rw [transport_apply]
      exact hg w
    · intro hg w
      rw [← transport_apply F g w]
      exact hg _

/-- Index the actual Weil subgroups by the same characters as the transfer rows. -/
def weilDatumEquiv : Graph (localWeilGroup F) ≃ Datum F.Carrier :=
  (graphEquiv _).symm.trans ((quadraticTransport F).trans (squareClassEquiv F.Carrier))

/-- The normalized factor evaluated at the reciprocity image recovers the first
coordinate of the unique point of the subgroup over `w`. -/
theorem mem_iff_factor (H : Graph (localWeilGroup F)) (z : ℂˣ) (w : localWeilGroup F) :
    (z, w) ∈ H.val ↔ (z : ℂ) = factor (weilDatumEquiv F H) (weilToUnits F w) := by
  obtain ⟨g, rfl⟩ := (graphEquiv _).surjective H
  unfold weilDatumEquiv
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  change z = g.val w ↔ (z : ℂ) = (transport F g.val (weilToUnits F w) : ℂ)
  rw [transport_apply, Units.val_inj]

/-- The two-point factor is the quotient of the two first coordinates. -/
theorem factor_ratio (H : Graph (localWeilGroup F)) {a b : ℂˣ} {v w : localWeilGroup F}
    (ha : (a, v) ∈ H.val) (hb : (b, w) ∈ H.val) :
    factor (weilDatumEquiv F H) (weilToUnits F v / weilToUnits F w) = (a : ℂ) / (b : ℂ) := by
  apply (eq_div_iff b.ne_zero).mpr
  rw [(mem_iff_factor F H a v).mp ha, (mem_iff_factor F H b w).mp hb,
    ← factor_mul, div_mul_cancel]

end Weil

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
