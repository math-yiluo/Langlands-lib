import Langlands.Endoscopy.Rigid.Global.GeometricInterpolation
import Langlands.Endoscopy.Rigid.Global.BandLocalization

/-! # Assembling induced local band elements in the geometric adeles

Kaletha, *Global rigid inner forms*, §3.5. Each finite projection uses
only the local terms at the places of its index.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois LevelPoints GeometricAdeles Filter Topology

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F))

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F

/-- Families in the product of the induced local bands. -/
structure InducedBand where
  val : ∀ v : Place F, Γ → U (Completion v) (AlgebraicClosure (Completion v))
  continuous : ∀ v, Continuous (val v)
  equivariant : ∀ v d t, val v (decomp ι v d * t) = d • val v t

namespace InducedBand

variable {ι} (x : InducedBand ι) (i : Index F)

private theorem locallyConstant_smul (φ : M ι i) : IsLocallyConstant (fun t : Γ => t • φ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  have ho := i.level.subgroup.toOpenSubgroup.isOpen
  have h : ∀ᶠ s : Γ in 𝓝 t, s⁻¹ * t ∈ i.level.subgroup :=
    (continuousAt_inv.mul continuousAt_const).eventually
      (ho.mem_nhds (by simp))
  filter_upwards [h] with s hs
  have e : (s⁻¹ * t)⁻¹ • φ = φ := by
    ext v θ
    rw [M.smul_val, inv_inv]
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective θ
    change φ.val v (((s⁻¹ * t : Γ) : i.level.Quot) * (τ : i.level.Quot)) = _
    rw [(QuotientGroup.eq_one_iff _).mpr hs, one_mul]
  rw [mul_inv_rev, inv_inv, mul_smul] at e
  exact (inv_smul_eq_iff.mp e)

/-- The transported character at the conjugate indexed by `t`. -/
def value (φ : M ι i) (v : Place F) (t : Γ) : (AlgebraicClosure (Completion v))ˣ :=
  (proj ι i _ (bandLocalization ι v (x.val v t))).eval (t • φ)

theorem value_lc (φ : M ι i) (v : Place F) : IsLocallyConstant (x.value i φ v) := by
  have hc := (proj ι i _).continuous.comp ((bandLocalization ι v).continuous.comp (x.continuous v))
  exact ((IsLocallyConstant.iff_continuous _).mpr hc).comp₂ (locallyConstant_smul i φ) eval

theorem value_equivariant (φ : M ι i) (v : Place F)
    (d : Gal(AlgebraicClosure (Completion v)/Completion v)) (t : Γ) :
    x.value i φ v (decomp ι v d * t) = d • x.value i φ v t := by
  unfold value
  rw [x.equivariant, bandLocalization_smul_eval, mul_smul, inv_smul_smul]
  rfl

/-- The unit for one character, formed with the finite support of its level. -/
def unit (φ : M ι i) : Āˣ :=
  ∏ v ∈ i.places, localUnit ι v (x.value i φ v) (x.value_lc i φ v) (x.value_equivariant i φ v)

theorem evaluateUnit_unit (φ : M ι i) (v : Place F) (t : Γ) :
    evaluateUnit ι v t (x.unit i φ) = x.value i φ v t := by
  rw [unit, map_prod]
  by_cases hv : v ∈ i.places
  · rw [Finset.prod_eq_single_of_mem v hv, evaluateUnit_localUnit]
    exact fun w _ hw => evaluateUnit_localUnit_ne _ _ _ _ _ (Ne.symm hw) _
  · rw [Finset.prod_eq_one, value, proj_bandLocalization_outside hv, one_eval]
    exact fun w hw => evaluateUnit_localUnit_ne _ _ _ _ _ (fun e : v = w => hv (e.symm ▸ hw)) _

/-- The adelic point at level `i`. -/
def point : LevelPoints ι i Ā := ofEval (x.unit i) (by
    apply ext_units ι
    intro v t
    rw [evaluateUnit_unit, value, smul_zero, eval_zero, map_one]) (by
    intro φ ψ
    apply ext_units ι
    intro v t
    rw [map_mul, evaluateUnit_unit, evaluateUnit_unit, evaluateUnit_unit]
    simp only [value, smul_add, eval_add])

theorem point_eval (φ : M ι i) : (x.point i).eval φ = x.unit i φ := rfl

theorem point_transition {i j : Index F} (h : i ≤ j) :
    transition ι Ā h (x.point j) = x.point i := by
  apply LevelPoints.ext
  intro φ
  apply ext_units ι
  intro v t
  rw [transition_eval, point_eval, point_eval, evaluateUnit_unit, evaluateUnit_unit]
  unfold value
  rw [← inflate_smul, ← transition_eval, proj_transition]

/-- The point of the inverse limit over the geometric adeles. -/
def assemble : P ι Ā := ⟨x.point, fun _ _ h => x.point_transition h⟩

variable (ι) in
/-- Evaluate at a place with the character translated back to the chosen lift. -/
def coordinate (v : Place F) (t : Γ) (φ : M ι i) : P ι Ā →* (AlgebraicClosure (Completion v))ˣ where
  toFun p := evaluateUnit ι v t ((proj ι i _ p).eval (t⁻¹ • φ))
  map_one' := by rw [map_one, one_eval, map_one]
  map_mul' p q := by rw [map_mul, mul_eval, map_mul]

theorem coordinate_smul (v : Place F) (t σ : Γ) (φ : M ι i) (p : P ι Ā) :
    coordinate ι i v t φ (σ • p) = coordinate ι i v (t * σ) φ p := by
  change evaluateUnit ι v t ((proj ι i _ (σ • p)).eval (t⁻¹ • φ)) =
    evaluateUnit ι v (t * σ) ((proj ι i _ p).eval ((t * σ)⁻¹ • φ))
  rw [proj_adelic_smul, adelic_smul_eval, evaluateUnit_actUnits, mul_inv_rev, mul_smul]

theorem coordinate_assemble (v : Place F) (t : Γ) (φ : M ι i) :
    coordinate ι i v t φ x.assemble = (proj ι i _ (bandLocalization ι v (x.val v t))).eval φ := by
  change evaluateUnit ι v t (x.unit i (t⁻¹ • φ)) = _
  rw [evaluateUnit_unit, value, smul_inv_smul]

theorem coordinate_ext {p q : P ι Ā}
    (h : ∀ i v t φ, coordinate ι i v t φ p = coordinate ι i v t φ q) : p = q := by
  refine Subtype.ext (funext fun j => LevelPoints.ext fun φ => ext_units ι fun v t => ?_)
  have e := h j v t (t • φ)
  change evaluateUnit ι v t ((p.val j).eval (t⁻¹ • t • φ)) =
    evaluateUnit ι v t ((q.val j).eval (t⁻¹ • t • φ)) at e
  rwa [inv_smul_smul] at e

private theorem eventually_equal {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace Z] [DiscreteTopology Z] {f : X × Y → Z}
    (hf : Continuous f) (a : X) : ∀ᶠ b in 𝓝 a, ∀ t, f (b, t) = f (a, t) := by
  let W := {p : X × Y | f p = f (a, p.2)}
  have ho : IsOpen W := (isOpen_discrete (Set.diagonal Z)).preimage
    (hf.prodMk (hf.comp (continuous_const.prodMk continuous_snd)))
  have hs : ({a} : Set X) ×ˢ Set.univ ⊆ W := by
    rintro ⟨b, t⟩ ⟨(rfl : b = a), _⟩
    rfl
  obtain ⟨U, V, hu, -, ha, ht, hw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  filter_upwards [hu.mem_nhds (ha (Set.mem_singleton a))] with b hb t
  exact hw (a := (b, t)) ⟨hb, ht (Set.mem_univ t)⟩

/-- Joint continuity of each local family suffices for the assembled family. -/
theorem continuous_assemble {X : Type*} [TopologicalSpace X] (f : X → InducedBand ι)
    (hf : ∀ v, Continuous (fun p : X × Γ => (f p.1).val v p.2)) :
    Continuous (fun a => (f a).assemble) := by
  suffices hc : ∀ j, Continuous (fun a => (f a).point j) from (continuous_pi hc).subtype_mk _
  intro j
  rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_eventually_eq]
  intro a
  let g := fun v (p : X × Γ) => proj ι j _ (bandLocalization ι v ((f p.1).val v p.2))
  have hg : ∀ᶠ b in 𝓝 a, ∀ v ∈ j.places, ∀ t, g v (b, t) = g v (a, t) := by
    apply (eventually_all_finset j.places).mpr
    exact fun v _ => eventually_equal ((proj ι j _).continuous.comp
      ((bandLocalization ι v).continuous.comp (hf v))) a
  filter_upwards [hg] with b hb
  apply LevelPoints.ext
  intro φ
  apply ext_units ι
  intro v t
  rw [point_eval, point_eval, evaluateUnit_unit, evaluateUnit_unit]
  unfold value
  by_cases h : v ∈ j.places
  · exact congrArg (fun z => z.eval (t • φ)) (hb v h t)
  · rw [proj_bandLocalization_outside h, proj_bandLocalization_outside h]

end InducedBand

end Langlands.Endoscopy.Rigid.Global
