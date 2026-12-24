import Langlands.Endoscopy.Cover.QuadraticWeilChoice
import Langlands.Endoscopy.EllipticSL2.ContinuousChi

/-! # Continuous elliptic SL₂ choices with the relative Weil topology -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative Data.SL2EllipticTorus
open NormalizedTwoCocycle.Extension
open scoped Classical MatrixGroups
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_ring

variable {F : Type} [NontriviallyNormedField F] (d : F) (u : Fˣ)
local notation "W" => Relative d u

theorem relative_topologicalGroup : IsTopologicalGroup W := by
  let : ContinuousSMul ℤˣ (Extension d)ˣ := by
    constructor
    apply continuous_prod_of_discrete_left.mpr
    intro i
    by_cases hi : i = 1
    · simp only [quadraticSmul_eq, ite_eq_left hi]
      exact continuous_id
    · simp only [quadraticSmul_eq, ite_eq_right hi]
      exact extension_units_star_continuous d
  exact topologicalGroup (quadraticClass d u) continuous_of_discreteTopology

attribute [local instance] relative_topologicalGroup

theorem parity_open : IsOpen ((parity d u).ker : Set W) :=
  (isOpen_discrete ({1} : Set ℤˣ)).preimage (continuous_projection (quadraticClass d u))

theorem unitLift_continuous : Continuous (unitLift d u) :=
  continuous_inl (quadraticClass d u)

theorem section_continuous : Continuous (relativeSection d u) :=
  continuous_weylHom _ _ (parity_open d u)

variable [CharZero F] [Fact (¬ IsSquare d)] (χ : (Extension d)ˣ →ₜ* ℂˣ)

/-- The product topology, a continuous character and the indicated `a`-datum scale. -/
def topologicalChoice (s : Fˣ) : SL2.Choice d W :=
  weilChoice (parity_open d u) χ.toMonoidHom s

variable {d u χ}

theorem weilChi_continuous (hu : u ∉ normSubgroup d) (hχ : IsChi d χ.toMonoidHom) :
    IsContinuousWeilChiDatum (fieldProjection d u) (fieldSign d) SL2.roots
      (weilChi d u χ.toMonoidHom) := by
  refine ⟨fieldWeil_data hu hχ, ?_⟩
  intro n _
  have hc := χ.continuous.comp ((continuous_left (quadraticClass d u)).comp
    (continuous_subtype_val (p := fun v => v ∈ plusStabilizer (fieldProjection d u) (fieldSign d) n)))
  unfold weilChi
  by_cases hn : n = 2
  · simp only [ite_eq_left hn]
    exact hc
  · simp only [ite_eq_right hn]
    exact continuous_inv.comp hc

omit [CharZero F] in
theorem relativeChiMatrix_continuous (u : Fˣ) (hχ : IsChi d χ.toMonoidHom) :
    Continuous (relativeChiMatrix u χ.toMonoidHom) := by
  have he : ⇑(relativeChiMatrix u χ.toMonoidHom) =
      fun w : Relative d u => torus (χ w.left ^ 2) * relativeSection d u w := by
    funext w
    rw [relativeChiMatrix_apply hχ, chiValue_eq]
    rfl
  rw [he]
  exact (continuous_torus.comp ((χ.continuous.comp
    (continuous_left (quadraticClass d u))).pow 2)).mul (section_continuous d u)

omit [CharZero F] in
theorem relativeChiParameter_continuous (u : Fˣ) (hχ : IsChi d χ.toMonoidHom) (n : ℤ) :
    Continuous (fun w : Relative d u =>
      relativeParameter d u (inverseRestriction χ.toMonoidHom) w (ofAdd n)) := by
  simp only [relativeParameter_chi d u hχ, chiValue_eq]
  change Continuous fun w : Relative d u => ((χ w.left ^ 2)⁻¹) ^ n
  exact ((χ.continuous.comp (continuous_left (quadraticClass d u))).pow 2).inv.zpow n

variable (s : Fˣ) (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
  (hχ : IsChi d χ.toMonoidHom)

include hl hu hχ in
theorem topologicalChoice_spec :
    SL2.IsChoice (topologicalChoice d u χ s) χ.toMonoidHom s ∧
    IsContinuousChiDatum (fieldSign d) SL2.roots (fieldChi d χ.toMonoidHom) ∧
    IsContinuousWeilChiDatum (fieldProjection d u) (fieldSign d) SL2.roots
      (weilChi d u χ.toMonoidHom) ∧
    SL2.IsComparison (topologicalChoice d u χ s)
      (relativeParameter d u (inverseRestriction χ.toMonoidHom)) ∧
    SL2.BaseChange (topologicalChoice d u χ s) := by
  have hc := weilChoice_isChoice (parity_open d u) s hl hu hχ
  refine ⟨hc, fieldChi_continuous (χ := χ.toMonoidHom) χ.continuous, weilChi_continuous hu hχ,
    weilChoice_comparison (parity_open d u) s hu hχ, ?_⟩
  intro c _ h x
  change IsDualCocycle (fieldProjection d u) (fieldSign d) c at h
  simp only [IsDualCocycle, fieldProjection_dual] at h
  exact relativePair_apply hl hu h x

include hl hu hχ in
theorem topologicalChoice_agrees (v : AbsoluteValue F ℝ) {L : ℂ}
    (hL : L ^ 2 = normWeight d (-1)) (t : Fˣ) (z : Torus d) (δ : SL(2, F)) :
    SL2.Agrees (topologicalChoice d u χ s) v L t z δ :=
  relativeChoice_agrees (topologicalChoice d u χ s)
    (topologicalChoice_spec s hl hu hχ).1 rfl hl hu hχ v hL t z δ

end Langlands.Endoscopy.Cover.EndoscopicSL2
