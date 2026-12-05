import Langlands.AbelianScheme.ComplexAppellHumbertStatement
import Langlands.AlgebraicGeometry.Picard.InverseSectionContraction
import Langlands.AlgebraicGeometry.LinearSystem.TwistComparison
import Langlands.AlgebraicGeometry.Modules.PowerContractionLocus
import Langlands.AlgebraicGeometry.Picard.OpenImmersionIdealLocalFreeness
import Langlands.AlgebraicGeometry.Picard.ProperAmpleClosedImmersionBySectionsProof

/-! # Theta functions of sections of powers of a line bundle on a complex abelian scheme

Let `c : ExponentialCoordinate u L` be coordinates of a line bundle `L` on a complex abelian
scheme `A` along the exponential `u`. A global section `s` of `L^{⊗n}` is written on an open
`V` as `s|_V = a • f^{⊗n}`, with `f` a frame of `L` on `V` and `a` a regular function on `V`.
Its theta function is `θ_s(z) = a(exp z) · c(f)(z)^n` for `exp z ∈ V`. This value does not
depend on the presentation, `θ_s` is entire, it satisfies `θ_s(z + l) = e_l(z)^n θ_s(z)` when
`c` is an Appell–Humbert coordinate with factor `e_l`, and `θ_s(z) ≠ 0` exactly when `exp z`
lies in the generation locus `L.sectionOpen s`.

The module also shows that complex points of an affine open are separated by the values of
regular functions on it (`eq_of_forall_complexLocalValue_eq`). -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Filter Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme.ComplexAppellHumbert

open Langlands.AlgebraicGeometry.Picard Langlands.SchemeModule Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules.PowerContraction
open Langlands.AlgebraicGeometry.Picard.InverseSectionContraction
open Langlands.AlgebraicGeometry.LinearSystem
open Langlands.AlgebraicGeometry.Picard.ProperAmpleClosedImmersionBySections

variable {A : AbelianScheme ComplexBase}

section Evaluation

variable (p : ComplexPoints A)

theorem complexLocalValue_of_mem (U : A.X.left.Opens) (a : Γ(A.X.left, U))
    (hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U) :
    complexLocalValue A p U a = pointEval A.X p.toMul (A.X.left.presheaf.germ U _ hp a) := by
  unfold complexLocalValue
  simp only [hp, ↓reduceDIte]

theorem complexLocalValue_of_not_mem (U : A.X.left.Opens) (a : Γ(A.X.left, U))
    (hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∉ U) :
    complexLocalValue A p U a = 0 := by
  unfold complexLocalValue
  simp only [hp, ↓reduceDIte]

theorem complexLocalValue_res {U V : A.X.left.Opens} (h : V ≤ U) (a : Γ(A.X.left, U))
    (hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ V) :
    complexLocalValue A p V (A.X.left.presheaf.map (homOfLE h).op a) =
      complexLocalValue A p U a := by
  rw [complexLocalValue_of_mem p V _ hp, complexLocalValue_of_mem p U _ (h hp),
    TopCat.Presheaf.germ_res_apply]

theorem complexLocalValue_mul (U : A.X.left.Opens) (a b : Γ(A.X.left, U))
    (hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U) :
    complexLocalValue A p U (a * b) = complexLocalValue A p U a * complexLocalValue A p U b := by
  rw [complexLocalValue_of_mem p U _ hp, complexLocalValue_of_mem p U _ hp,
    complexLocalValue_of_mem p U _ hp, map_mul, map_mul]

theorem complexLocalValue_pow (U : A.X.left.Opens) (a : Γ(A.X.left, U)) (n : ℕ)
    (hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U) :
    complexLocalValue A p U (a ^ n) = complexLocalValue A p U a ^ n := by
  rw [complexLocalValue_of_mem p U _ hp, complexLocalValue_of_mem p U _ hp, map_pow, map_pow]

theorem complexLocalValue_one (U : A.X.left.Opens)
    (hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U) :
    complexLocalValue A p U 1 = 1 := by
  rw [complexLocalValue_of_mem p U _ hp, map_one, map_one]

theorem complexLocalValue_ne_zero_iff (U : A.X.left.Opens) (a : Γ(A.X.left, U))
    (hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U) :
    complexLocalValue A p U a ≠ 0 ↔
      p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ A.X.left.basicOpen a := by
  rw [complexLocalValue_of_mem p U _ hp, Scheme.mem_basicOpen _ _ _ hp]
  constructor
  · intro h
    have hu : IsUnit (pointEval A.X p.toMul (A.X.left.presheaf.germ U _ hp a)) :=
      IsUnit.mk0 _ h
    have hu' : IsUnit ((p.toMul.left.stalkMap (IsLocalRing.closedPoint ℂ)).hom
        (A.X.left.presheaf.germ U _ hp a)) :=
      (MulEquiv.isUnit_map (closedStalkEquiv (k := ℂ)).toMulEquiv).mp hu
    exact isUnit_of_map_unit _ _ hu'
  · intro h
    exact (h.map (pointEval A.X p.toMul)).ne_zero

/-- On an affine open, complex points are separated by the values of regular functions. -/
theorem eq_of_forall_complexLocalValue_eq {U : A.X.left.Opens} (hU : IsAffineOpen U)
    {p q : ComplexPoints A} (hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U)
    (hq : q.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U)
    (h : ∀ g : Γ(A.X.left, U), complexLocalValue A p U g = complexLocalValue A q U g) :
    p = q := by
  have hmem : ∀ g : Γ(A.X.left, U), p.toMul.left (IsLocalRing.closedPoint ℂ) ∈
      A.X.left.basicOpen g → q.toMul.left (IsLocalRing.closedPoint ℂ) ∈ A.X.left.basicOpen g :=
    fun g hg => (complexLocalValue_ne_zero_iff q U g hq).mp
      ((h g) ▸ (complexLocalValue_ne_zero_iff p U g hp).mpr hg)
  have hmem' : ∀ g : Γ(A.X.left, U), q.toMul.left (IsLocalRing.closedPoint ℂ) ∈
      A.X.left.basicOpen g → p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ A.X.left.basicOpen g :=
    fun g hg => (complexLocalValue_ne_zero_iff p U g hp).mp
      ((h g).symm ▸ (complexLocalValue_ne_zero_iff q U g hq).mpr hg)
  have hins : Inseparable (p.toMul.left (IsLocalRing.closedPoint ℂ))
      (q.toMul.left (IsLocalRing.closedPoint ℂ)) := by
    rw [inseparable_iff_forall_isOpen]
    intro W hW
    constructor
    · intro hpW
      obtain ⟨g, hgW, hpg⟩ := hU.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨_, hpW⟩ hp
      exact hgW (hmem g hpg)
    · intro hqW
      obtain ⟨g, hgW, hqg⟩ := hU.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨_, hqW⟩ hq
      exact hgW (hmem' g hqg)
  have hpq : p.toMul = q.toMul :=
    Over.OverMorphism.ext (ext_of_apply_closedPoint_eq A.X.hom (by simp) (by simp) hins.eq)
  exact Additive.toMul.injective hpq

end Evaluation

variable (u : ComplexExponential A)

/-- The exponential preimage of an open set is open. -/
theorem isOpen_setOf_expPoint_mem (U : A.X.left.Opens) :
    IsOpen {w : Fin u.dimension → ℂ | u.expPoint w ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hc := (u.analyticAt w U 1 hw).continuousAt
  have hv : complexLocalValue A (u.exp w) U 1 = 1 := complexLocalValue_one _ U hw
  have hne : ∀ᶠ y in 𝓝 w, complexLocalValue A (u.exp y) U 1 ≠ 0 :=
    hc.eventually_ne (by rw [hv]; exact one_ne_zero)
  filter_upwards [hne] with y hy
  by_contra h
  exact hy (complexLocalValue_of_not_mem _ U 1 h)

theorem expPoint_add_period (w : Fin u.dimension → ℂ) (l : u.periodLattice) :
    u.expPoint (w + l) = u.expPoint w := by
  have hl : u.exp l = 0 := l.2
  simp only [ComplexExponential.expPoint, map_add, hl, add_zero]

theorem exp_add_period (w : Fin u.dimension → ℂ) (l : u.periodLattice) :
    u.exp (w + l) = u.exp w := by
  have hl : u.exp l = 0 := l.2
  rw [map_add, hl, add_zero]

section Chart

variable {L : LineBundle A.X.left} {n : ℕ}

/-- A local presentation of a global section `s` of `L^{⊗n}`: a frame `frame` of `L` on an
open `V` and the coefficient `coeff` with `s|_V = coeff • frame^{⊗n}`. -/
structure ThetaChart (s : L.powSections n) where
  /-- The open on which the frame lives. -/
  V : A.X.left.Opens
  /-- A frame of `L` on `V`. -/
  frame : Γ(L.obj, V)
  /-- The frame generates `L` freely on every open inside `V`. -/
  isFrameOn : Scheme.Modules.IsFrameOn frame V
  /-- The coefficient of `s` against the `n`-th tensor power of the frame. -/
  coeff : Γ(A.X.left, V)
  eq : sectionRes (tensorPow L.obj n) s V = coeff • powSection frame n

namespace ThetaChart

variable {s : L.powSections n}

/-- Every point lies in the open of some chart. -/
theorem exists_mem (s : L.powSections n) (x : A.X.left) : ∃ ch : ThetaChart s, x ∈ ch.V := by
  obtain ⟨V, hxV, f, hf⟩ := OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne L.property x
  obtain ⟨a, ha⟩ := (isFrameOn_bijective (isFrameOn_powSection hf n)).2
    (sectionRes (tensorPow L.obj n) s V)
  exact ⟨⟨V, f, hf, a, ha.symm⟩, hxV⟩

/-- The presentation restricted to a smaller open. -/
theorem res_eq (ch : ThetaChart s) {W : A.X.left.Opens} (h : W ≤ ch.V) :
    sectionRes (tensorPow L.obj n) s W =
      A.X.left.presheaf.map (homOfLE h).op ch.coeff •
        powSection (L.obj.presheaf.map (homOfLE h).op ch.frame) n := by
  rw [← sectionRes_res _ s h, ch.eq, Scheme.Modules.map_smul, powSection_restrict]

/-- The coefficient is invertible wherever `s` generates. -/
theorem isUnit_res_coeff (ch : ThetaChart s) :
    IsUnit (A.X.left.presheaf.map (homOfLE (inf_le_left : ch.V ⊓ L.sectionOpen s ≤ ch.V)).op
      ch.coeff) := by
  set W := ch.V ⊓ L.sectionOpen s
  have hW : W ≤ ch.V := inf_le_left
  have hs := isFrameOn_sectionRes (tensorPow L.obj n) s (inf_le_right : W ≤ L.sectionOpen s)
  have hp := isFrameOn_powSection (isFrameOn_res ch.isFrameOn hW) n
  obtain ⟨b, hb, hbs⟩ := exists_isUnit_smul_of_isFrameOn hp hs
  rw [ch.res_eq hW] at hbs
  have hinj := (isFrameOn_bijective hp).1 hbs
  simp only at hinj
  rw [hinj]
  exact hb

/-- The generation locus of the coefficient lies in the generation locus of `s`. -/
theorem basicOpen_coeff_le (ch : ThetaChart s) :
    A.X.left.basicOpen ch.coeff ≤ L.sectionOpen s := by
  set D := A.X.left.basicOpen ch.coeff
  have hD : D ≤ ch.V := A.X.left.basicOpen_le ch.coeff
  have hunit : IsUnit (A.X.left.presheaf.map (homOfLE hD).op ch.coeff) :=
    A.X.left.toRingedSpace.isUnit_res_basicOpen ch.coeff
  have hframe := isFrameOn_unit_smul
    (isFrameOn_powSection (isFrameOn_res ch.isFrameOn hD) n) hunit
  rw [← ch.res_eq hD] at hframe
  refine le_trivializationOpen_of_frame _ s D fun W hW => ?_
  have hb := hframe hW hW
  rw [sectionRes_res] at hb
  exact hb

end ThetaChart

variable {u : ComplexExponential A} (c : ExponentialCoordinate u L)

/-- The coordinate of a frame never vanishes. -/
theorem coord_ne_zero_of_isFrameOn {V : A.X.left.Opens} {f : Γ(L.obj, V)}
    (hf : Scheme.Modules.IsFrameOn f V) {z : Fin u.dimension → ℂ} (hz : u.expPoint z ∈ V) :
    c.coord V f z ≠ 0 := by
  obtain ⟨U, e, hzU, he⟩ := c.nondegenerate z
  have hzW : u.expPoint z ∈ V ⊓ U := ⟨hz, hzU⟩
  obtain ⟨g, hg⟩ := (isFrameOn_bijective (isFrameOn_res hf (inf_le_left : V ⊓ U ≤ V))).2
    (L.obj.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op e)
  beta_reduce at hg
  have h1 := c.restrict U (V ⊓ U) inf_le_right e z hzW
  rw [← hg, c.smul (V ⊓ U) _ _ z hzW, c.restrict V (V ⊓ U) inf_le_left f z hzW] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact he h1.symm

/-- Two presentations of the same section of `L^{⊗n}` on `V` give the same value. -/
theorem localValue_eq_of_smul_eq {V : A.X.left.Opens} {f f' : Γ(L.obj, V)}
    (hf : Scheme.Modules.IsFrameOn f V) {a a' : Γ(A.X.left, V)}
    (h : a • powSection f n = a' • powSection f' n) {z : Fin u.dimension → ℂ}
    (hz : u.expPoint z ∈ V) :
    complexLocalValue A (u.exp z) V a * c.coord V f z ^ n =
      complexLocalValue A (u.exp z) V a' * c.coord V f' z ^ n := by
  obtain ⟨b, hb⟩ := (isFrameOn_bijective hf).2 f'
  beta_reduce at hb
  subst hb
  rw [powSection_smul, smul_smul] at h
  have ha := (isFrameOn_bijective (isFrameOn_powSection hf n)).1 h
  rw [ha, c.smul V b f z hz, complexLocalValue_mul _ V _ _ hz, complexLocalValue_pow _ V _ _ hz]
  ring

namespace ThetaChart

variable {s : L.powSections n}

/-- The local value `coeff(exp z) · c(frame)(z)^n` of a chart. -/
def value (ch : ThetaChart s) (z : Fin u.dimension → ℂ) : ℂ :=
  complexLocalValue A (u.exp z) ch.V ch.coeff * c.coord ch.V ch.frame z ^ n

/-- Two charts give the same value at every point of both opens. -/
theorem value_eq (ch ch' : ThetaChart s) {z : Fin u.dimension → ℂ} (hz : u.expPoint z ∈ ch.V)
    (hz' : u.expPoint z ∈ ch'.V) : ch.value c z = ch'.value c z := by
  have hW : u.expPoint z ∈ ch.V ⊓ ch'.V := ⟨hz, hz'⟩
  have h₁ : ch.V ⊓ ch'.V ≤ ch.V := inf_le_left
  have h₂ : ch.V ⊓ ch'.V ≤ ch'.V := inf_le_right
  have key := localValue_eq_of_smul_eq c (isFrameOn_res ch.isFrameOn h₁)
    ((ch.res_eq h₁).symm.trans (ch'.res_eq h₂)) hW
  unfold value
  rw [← complexLocalValue_res _ h₁ _ hW, ← c.restrict ch.V _ h₁ _ z hW,
    ← complexLocalValue_res _ h₂ _ hW, ← c.restrict ch'.V _ h₂ _ z hW]
  exact key

end ThetaChart

/-- A chosen chart whose open contains `x`. -/
def chartAt (s : L.powSections n) (x : A.X.left) : ThetaChart s :=
  (ThetaChart.exists_mem s x).choose

theorem mem_chartAt (s : L.powSections n) (x : A.X.left) : x ∈ (chartAt s x).V :=
  (ThetaChart.exists_mem s x).choose_spec

/-- The theta function of a global section `s` of `L^{⊗n}`: in a chart `s|_V = a • f^{⊗n}` it
is `z ↦ a(exp z) · c(f)(z)^n`. -/
def theta (s : L.powSections n) (z : Fin u.dimension → ℂ) : ℂ :=
  (chartAt s (u.expPoint z)).value c z

theorem theta_eq_value {s : L.powSections n} (ch : ThetaChart s) {z : Fin u.dimension → ℂ}
    (hz : u.expPoint z ∈ ch.V) : theta c s z = ch.value c z :=
  ThetaChart.value_eq c _ ch (mem_chartAt s _) hz

/-- Theta functions are holomorphic. -/
theorem analyticAt_theta (s : L.powSections n) (z : Fin u.dimension → ℂ) :
    AnalyticAt ℂ (theta c s) z := by
  set ch := chartAt s (u.expPoint z)
  have hz : u.expPoint z ∈ ch.V := mem_chartAt s _
  have hval : AnalyticAt ℂ (fun y => complexLocalValue A (u.exp y) ch.V ch.coeff *
      c.coord ch.V ch.frame y ^ n) z :=
    (u.analyticAt z ch.V ch.coeff hz).mul ((c.analyticAt ch.V ch.frame z hz).pow n)
  refine hval.congr ?_
  filter_upwards [(isOpen_setOf_expPoint_mem u ch.V).mem_nhds hz] with y hy
  exact (theta_eq_value c ch hy).symm

theorem differentiable_theta (s : L.powSections n) : Differentiable ℂ (theta c s) :=
  fun z => (analyticAt_theta c s z).differentiableAt

/-- The transformation law `θ(z + l) = e_l(z)^n θ(z)`. -/
theorem theta_add_period {F : ComplexIntegralAlternatingForm u.periodLattice}
    {α : u.periodLattice → ℂ} (hc : c.IsAppellHumbert F α) (s : L.powSections n)
    (z : Fin u.dimension → ℂ) (l : u.periodLattice) :
    theta c s (z + l) = appellHumbertFactor F.realForm α l z ^ n * theta c s z := by
  set ch := chartAt s (u.expPoint z)
  have hz : u.expPoint z ∈ ch.V := mem_chartAt s _
  have hz' : u.expPoint (z + l) ∈ ch.V := by rw [expPoint_add_period]; exact hz
  rw [theta_eq_value c ch hz', theta_eq_value c ch hz]
  unfold ThetaChart.value
  rw [hc.2 ch.V ch.frame l z hz, exp_add_period, mul_pow]
  ring

/-- The theta function vanishes exactly off the generation locus of `s`. -/
theorem theta_ne_zero_iff (s : L.powSections n) (z : Fin u.dimension → ℂ) :
    theta c s z ≠ 0 ↔ u.expPoint z ∈ L.sectionOpen s := by
  set ch := chartAt s (u.expPoint z)
  have hz : u.expPoint z ∈ ch.V := mem_chartAt s _
  rw [theta_eq_value c ch hz]
  unfold ThetaChart.value
  rw [mul_ne_zero_iff, and_iff_left (pow_ne_zero _ (coord_ne_zero_of_isFrameOn c ch.isFrameOn hz))]
  constructor
  · intro h
    exact ch.basicOpen_coeff_le ((complexLocalValue_ne_zero_iff _ _ _ hz).mp h)
  · intro hs
    have hW : u.expPoint z ∈ ch.V ⊓ L.sectionOpen s := ⟨hz, hs⟩
    rw [← complexLocalValue_res _ (inf_le_left : ch.V ⊓ L.sectionOpen s ≤ ch.V) _ hW,
      complexLocalValue_ne_zero_iff _ _ _ hW, Scheme.basicOpen_of_isUnit _ ch.isUnit_res_coeff]
    exact hW

end Chart

end Langlands.AbelianScheme.ComplexAppellHumbert
