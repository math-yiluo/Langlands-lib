import Langlands.AbelianScheme.AppellHumbertHermitian
import Langlands.AbelianScheme.ComplexFibreCoordinate
import Langlands.AbelianScheme.ComplexWeilUnitComparison
import Langlands.AlgebraicGeometry.Modules.TensorFrameRatio
import Langlands.GroupScheme.Rational.UnipotentTorsionCenter

/-! # Finite Weil values of a line bundle with Appell–Humbert data -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Filter Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
  Langlands.SchemeModule.RigidifiedModule
open Langlands.GroupScheme PolarizedFiniteLevel

local notation "pb" => Scheme.Modules.pullback

/-- The complex number by which an automorphism of the structure module of `Spec ℂ` acts. -/
def autValue (θ : structureModule ComplexBase ≅ structureModule ComplexBase) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (structureAutScalar θ : Γ(ComplexBase, ⊤))

lemma autValue_trans (θ θ' : structureModule ComplexBase ≅ structureModule ComplexBase) :
    autValue (θ ≪≫ θ') = autValue θ * autValue θ' := by
  rw [autValue, autValue, autValue, structureAutScalar_trans, Units.val_mul, map_mul]

lemma autValue_refl : autValue (Iso.refl (structureModule ComplexBase)) = 1 := by
  rw [autValue, structureAutScalar_refl, Units.val_one, map_one]

lemma autValue_symm_mul (θ : structureModule ComplexBase ≅ structureModule ComplexBase) :
    autValue θ.symm * autValue θ = 1 := by
  rw [← autValue_trans, Iso.symm_self_id, autValue_refl]

lemma autValue_ne_zero (θ : structureModule ComplexBase ≅ structureModule ComplexBase) :
    autValue θ ≠ 0 :=
  right_ne_zero_of_mul_eq_one (autValue_symm_mul θ)

/-- The value of the pullback of an automorphism along a complex point is the value at the
point of its global unit. -/
lemma autValue_pullback {Y : Scheme.{0}} (b : ComplexBase ⟶ Y)
    (θ : structureModule Y ≅ structureModule Y) :
    autValue (structureAutPullback b θ) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (b.appTop (structureAutScalar θ : Γ(Y, ⊤))) := by
  rw [autValue, structureAutScalar_pullback]
  rfl

/-- Global functions of an open subscheme, viewed as functions on the open, take the same
values at points. -/
lemma appLE_comp_ι_topIso {Y X : Scheme.{0}} {V : X.Opens} (a : Y ⟶ V)
    (h : ⊤ ≤ (a ≫ V.ι) ⁻¹ᵁ V) (s : Γ(V.toScheme, ⊤)) :
    (a ≫ V.ι).appLE V ⊤ h (V.topIso.hom s) = a.appTop s := by
  have e₁ : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := fun x _ => x.2
  have e₂ : (⊤ : Y.Opens) ≤ a ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [← Scheme.Hom.appLE_comp_appLE a V.ι V ⊤ ⊤ e₁ e₂, ConcreteCategory.comp_apply]
  have hid : ∀ f : op (V.ι ''ᵁ ⊤) ⟶ op (V.ι ''ᵁ ⊤), X.presheaf.map f = 𝟙 _ := fun f => by
    rw [show f = 𝟙 _ from rfl, X.presheaf.map_id]
  have hs : V.ι.appLE V ⊤ e₁ (V.topIso.hom s) = s := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, hid]
    rfl
  have hid' : ∀ f : op (a ⁻¹ᵁ ⊤) ⟶ op ⊤, Y.presheaf.map f = 𝟙 _ := fun f => by
    rw [show f = 𝟙 _ from rfl, Y.presheaf.map_id]
  rw [hs, Scheme.Hom.appLE, ConcreteCategory.comp_apply, hid']
  rfl

section Ratio

variable {A : AbelianScheme ComplexBase} (u : ComplexExponential A) {L : LineBundle A.X.left}
  {c : ExponentialCoordinate u L} {F : ComplexIntegralAlternatingForm u.periodLattice}
  {α : u.periodLattice → ℂ} (hc : c.IsAppellHumbert F α)
  (pres : pullbackTensorComparisonIsIsoStatement.{0}) {N : A.X.left.Modules}
  {t : A.X.left ⟶ A.X.left} (Θ : (pb t).obj L.obj ≅ tensorObj N L.obj)

/-- Through `Θ : t^* L ≅ N ⊗ L`, a vector `ν` of the fibre of `N` at `q` and a vector of the
fibre of `L` at `q` give a vector of the fibre of `L` at `t(q)`. The coordinates of these
two vectors of `L` at `w + y'` and at `w` have a ratio that does not depend on the vector
at `q`; frames `Ψ₁, Ψ₂` of the two fibres of `L` are used to compute it. -/
def ratioCoord (y' : Fin u.dimension → ℂ) {q qt : ComplexBase ⟶ A.X.left} (hq : q ≫ t = qt)
    (w : Fin u.dimension → ℂ) (ν : (pb q).obj N ≅ structureModule ComplexBase)
    (Ψ₁ : (pb qt).obj L.obj ≅ structureModule ComplexBase)
    (Ψ₂ : (pb q).obj L.obj ≅ structureModule ComplexBase) : ℂ :=
  frameCoord u hc (w + y') qt Ψ₁ /
    (autValue (tensorFrameRatio pres Θ q ν (compIso q t qt hq L.obj ≪≫ Ψ₁) Ψ₂) *
      frameCoord u hc w q Ψ₂)

private lemma ratio_aux (f R g a₁ a₂ s₁ : ℂ) (h₁ : s₁ * a₁ = 1) (h₂ : a₂ ≠ 0) :
    f / a₁ / (s₁ * (R * a₂) * (g / a₂)) = f / (R * g) := by
  have ha₁ : a₁ ≠ 0 := right_ne_zero_of_mul_eq_one h₁
  rw [eq_inv_of_mul_eq_one_left h₁]
  field_simp

/-- The ratio does not depend on the frames. -/
lemma ratioCoord_trans_frames (y' : Fin u.dimension → ℂ) {q qt : ComplexBase ⟶ A.X.left}
    (hq : q ≫ t = qt) (w : Fin u.dimension → ℂ) (ν : (pb q).obj N ≅ structureModule ComplexBase)
    (Ψ₁ : (pb qt).obj L.obj ≅ structureModule ComplexBase)
    (Ψ₂ : (pb q).obj L.obj ≅ structureModule ComplexBase)
    (θ₁ θ₂ : structureModule ComplexBase ≅ structureModule ComplexBase) :
    ratioCoord u hc pres Θ y' hq w ν (Ψ₁ ≪≫ θ₁) (Ψ₂ ≪≫ θ₂) =
      ratioCoord u hc pres Θ y' hq w ν Ψ₁ Ψ₂ := by
  unfold ratioCoord
  rw [frameCoord_trans, frameCoord_trans, ← Iso.trans_assoc, tensorFrameRatio_trans_first,
    tensorFrameRatio_trans_right, autValue_trans, autValue_trans]
  exact ratio_aux _ _ _ _ _ _ (autValue_symm_mul θ₁) (autValue_ne_zero θ₂)

lemma ratioCoord_frames (y' : Fin u.dimension → ℂ) {q qt : ComplexBase ⟶ A.X.left}
    (hq : q ≫ t = qt) (w : Fin u.dimension → ℂ) (ν : (pb q).obj N ≅ structureModule ComplexBase)
    (Ψ₁ Ψ₁' : (pb qt).obj L.obj ≅ structureModule ComplexBase)
    (Ψ₂ Ψ₂' : (pb q).obj L.obj ≅ structureModule ComplexBase) :
    ratioCoord u hc pres Θ y' hq w ν Ψ₁ Ψ₂ = ratioCoord u hc pres Θ y' hq w ν Ψ₁' Ψ₂' := by
  obtain ⟨θ₁, rfl⟩ : ∃ θ, Ψ₁' = Ψ₁ ≪≫ θ := ⟨Ψ₁.symm ≪≫ Ψ₁', by simp⟩
  obtain ⟨θ₂, rfl⟩ : ∃ θ, Ψ₂' = Ψ₂ ≪≫ θ := ⟨Ψ₂.symm ≪≫ Ψ₂', by simp⟩
  exact (ratioCoord_trans_frames u hc pres Θ y' hq w ν Ψ₁ Ψ₂ θ₁ θ₂).symm

/-- Changing the vector of `N` by `θ` divides the ratio by the value of `θ`. -/
lemma ratioCoord_trans_left (y' : Fin u.dimension → ℂ) {q qt : ComplexBase ⟶ A.X.left}
    (hq : q ≫ t = qt) (w : Fin u.dimension → ℂ) (ν : (pb q).obj N ≅ structureModule ComplexBase)
    (Ψ₁ : (pb qt).obj L.obj ≅ structureModule ComplexBase)
    (Ψ₂ : (pb q).obj L.obj ≅ structureModule ComplexBase)
    (θ : structureModule ComplexBase ≅ structureModule ComplexBase) :
    ratioCoord u hc pres Θ y' hq w (ν ≪≫ θ) Ψ₁ Ψ₂ =
      ratioCoord u hc pres Θ y' hq w ν Ψ₁ Ψ₂ / autValue θ := by
  unfold ratioCoord
  rw [tensorFrameRatio_trans_left, autValue_trans, div_div,
    mul_right_comm (autValue _) (autValue θ)]

private lemma period_aux (e X f R g : ℂ) (he : e ≠ 0) :
    e * X * f / (R * (e * g)) = f / (R * g) * X := by
  rw [mul_left_comm R e g, mul_assoc e X f, mul_div_mul_left _ _ he, mul_comm X f,
    mul_div_right_comm]

/-- Translating `w` by a period `l` multiplies the ratio by `exp(π H(y', l))`. -/
lemma ratioCoord_add_period (y' : Fin u.dimension → ℂ) {q qt : ComplexBase ⟶ A.X.left}
    (hq : q ≫ t = qt) (w : Fin u.dimension → ℂ) (l : u.periodLattice)
    (ν : (pb q).obj N ≅ structureModule ComplexBase)
    (Ψ₁ : (pb qt).obj L.obj ≅ structureModule ComplexBase)
    (Ψ₂ : (pb q).obj L.obj ≅ structureModule ComplexBase) :
    ratioCoord u hc pres Θ y' hq (w + l) ν Ψ₁ Ψ₂ =
      ratioCoord u hc pres Θ y' hq w ν Ψ₁ Ψ₂ *
        Complex.exp ((Real.pi : ℂ) * appellHumbertHermitian F.realForm y' l) := by
  unfold ratioCoord
  rw [add_right_comm w (l : Fin u.dimension → ℂ) y', frameCoord_add_period,
    frameCoord_add_period, appellHumbertFactor_add]
  exact period_aux _ _ _ _ _ (appellHumbertFactor_ne_zero u hc l w)

/-- The ratio does not vanish when `q = exp w` and `qt = exp (w + y')`. -/
lemma ratioCoord_ne_zero (y' : Fin u.dimension → ℂ) {q qt : ComplexBase ⟶ A.X.left}
    (hq : q ≫ t = qt) (w : Fin u.dimension → ℂ) (hw : (u.exp w).toMul.left = q)
    (hw' : (u.exp (w + y')).toMul.left = qt) (ν : (pb q).obj N ≅ structureModule ComplexBase)
    (Ψ₁ : (pb qt).obj L.obj ≅ structureModule ComplexBase)
    (Ψ₂ : (pb q).obj L.obj ≅ structureModule ComplexBase) :
    ratioCoord u hc pres Θ y' hq w ν Ψ₁ Ψ₂ ≠ 0 :=
  div_ne_zero (frameCoord_ne_zero u hc (w + y') hw' Ψ₁)
    (mul_ne_zero (autValue_ne_zero _) (frameCoord_ne_zero u hc w hw Ψ₂))

end Ratio

/-- A frame of the fibre of a line bundle at a complex point. -/
def fibreFrame {A : AbelianScheme ComplexBase} (L : LineBundle A.X.left)
    (q : ComplexBase ⟶ A.X.left) : (pb q).obj L.obj ≅ structureModule ComplexBase :=
  (nonempty_fibreFrame (L := L) q).some

/-- The data of a translation `t` by `exp y'`, a multiplication map `m` by `n` on complex
points, a module `N` with `t^* L ≅ N ⊗ L`, and a trivialization of `m^* N`. -/
structure TranslationComparisonData {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
    (L : LineBundle A.X.left) where
  /-- The multiplier. -/
  n : ℕ
  /-- The translation vector `y'` in the universal cover. -/
  shift : Fin u.dimension → ℂ
  /-- The multiplication map. -/
  mul : A.X.left ⟶ A.X.left
  /-- The translation map. -/
  trans : A.X.left ⟶ A.X.left
  mul_point (z : Fin u.dimension → ℂ) :
    (u.exp z).toMul.left ≫ mul = (u.exp (n • z)).toMul.left
  trans_point (w : Fin u.dimension → ℂ) :
    (u.exp w).toMul.left ≫ trans = (u.exp (w + shift)).toMul.left
  /-- The module comparing `t^* L` with `L`. -/
  N : A.X.left.Modules
  /-- The comparison `t^* L ≅ N ⊗ L`. -/
  Θ : (pb trans).obj L.obj ≅ tensorObj N L.obj
  /-- The trivialization of `m^* N`. -/
  triv : (pb mul).obj N ≅ structureModule A.X.left

namespace TranslationComparisonData

variable {A : AbelianScheme ComplexBase} {u : ComplexExponential A} {L : LineBundle A.X.left}
  {c : ExponentialCoordinate u L} {F : ComplexIntegralAlternatingForm u.periodLattice}
  {α : u.periodLattice → ℂ} (hc : c.IsAppellHumbert F α)
  (pres : pullbackTensorComparisonIsIsoStatement.{0}) (D : TranslationComparisonData u L)

/-- The ratio of coordinates at `w + y'` and `w` for the vector of `N` at `m(a) = q` given
by the trivialization. -/
def pointValue (a q : ComplexBase ⟶ A.X.left) (ha : a ≫ D.mul = q) (w : Fin u.dimension → ℂ) :
    ℂ :=
  ratioCoord u hc pres D.Θ D.shift (rfl : q ≫ D.trans = q ≫ D.trans) w
    (evaluateFrame a ha D.triv) (fibreFrame L (q ≫ D.trans)) (fibreFrame L q)

lemma pointValue_congr {a a' q q' : ComplexBase ⟶ A.X.left} (ha : a ≫ D.mul = q)
    (ha' : a' ≫ D.mul = q') (e₁ : a = a') (e₂ : q = q') {w w' : Fin u.dimension → ℂ}
    (e₃ : w = w') : D.pointValue hc pres a q ha w = D.pointValue hc pres a' q' ha' w' := by
  subst e₁ e₂ e₃
  rfl

/-- The function `z ↦ pointValue (exp z) (exp (n z)) (n z)` on the universal cover. -/
def value (z : Fin u.dimension → ℂ) : ℂ :=
  D.pointValue hc pres (u.exp z).toMul.left (u.exp (D.n • z)).toMul.left (D.mul_point z) (D.n • z)

lemma exp_add_period (z : Fin u.dimension → ℂ) (l : u.periodLattice) :
    u.exp (z + l) = u.exp z := by
  rw [map_add, show u.exp (l : Fin u.dimension → ℂ) = 0 from l.2, add_zero]

/-- The transformation law of `value` under the periods. -/
theorem value_add_period (z : Fin u.dimension → ℂ) (l : u.periodLattice) :
    D.value hc pres (z + l) = D.value hc pres z *
      Complex.exp ((Real.pi : ℂ) *
        appellHumbertHermitian F.realForm D.shift ((D.n • l : u.periodLattice) : _)) := by
  have h₁ : (u.exp (z + l)).toMul.left = (u.exp z).toMul.left := by rw [exp_add_period]
  have h₂ : (u.exp (D.n • (z + l))).toMul.left = (u.exp (D.n • z)).toMul.left := by
    rw [smul_add, show D.n • (l : Fin u.dimension → ℂ) =
      ((D.n • l : u.periodLattice) : Fin u.dimension → ℂ) from rfl, exp_add_period]
  calc D.value hc pres (z + l)
      = D.pointValue hc pres (u.exp z).toMul.left (u.exp (D.n • z)).toMul.left (D.mul_point z)
          (D.n • z + ((D.n • l : u.periodLattice) : Fin u.dimension → ℂ)) :=
        D.pointValue_congr hc pres _ _ h₁ h₂ (smul_add _ _ _)
    _ = _ := ratioCoord_add_period u hc pres D.Θ D.shift rfl (D.n • z) (D.n • l) _ _ _

theorem value_ne_zero (z : Fin u.dimension → ℂ) : D.value hc pres z ≠ 0 :=
  ratioCoord_ne_zero u hc pres D.Θ D.shift rfl (D.n • z) rfl (D.trans_point _).symm _ _ _

section Chart

variable (C₁ C₂ : ModuleChart L.obj)

/-- The open of points `p` with `t(m(p))` in the first chart and `m(p)` in the second. -/
def chartOpen : A.X.left.Opens := D.mul ⁻¹ᵁ C₂.U ⊓ (D.mul ≫ D.trans) ⁻¹ᵁ C₁.U

/-- The factorization of `m` through the second chart over `chartOpen`. -/
def chartLift₂ : (D.chartOpen C₁ C₂).toScheme ⟶ C₂.U.toScheme :=
  IsOpenImmersion.lift C₂.U.ι ((D.chartOpen C₁ C₂).ι ≫ D.mul) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.2.1)

lemma chartLift₂_fac : D.chartLift₂ C₁ C₂ ≫ C₂.U.ι = (D.chartOpen C₁ C₂).ι ≫ D.mul :=
  IsOpenImmersion.lift_fac _ _ _

/-- The factorization of `t ∘ m` through the first chart over `chartOpen`. -/
def chartLift₁ : (D.chartOpen C₁ C₂).toScheme ⟶ C₁.U.toScheme :=
  IsOpenImmersion.lift C₁.U.ι (((D.chartOpen C₁ C₂).ι ≫ D.mul) ≫ D.trans) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.2.2)

lemma chartLift₁_fac :
    D.chartLift₁ C₁ C₂ ≫ C₁.U.ι = ((D.chartOpen C₁ C₂).ι ≫ D.mul) ≫ D.trans :=
  IsOpenImmersion.lift_fac _ _ _

/-- The ratio automorphism over `chartOpen`, in the frames of the two charts. -/
def chartRatio :
    structureModule (D.chartOpen C₁ C₂).toScheme ≅ structureModule (D.chartOpen C₁ C₂).toScheme :=
  tensorFrameRatio pres D.Θ ((D.chartOpen C₁ C₂).ι ≫ D.mul)
    (evaluateFrame (D.chartOpen C₁ C₂).ι rfl D.triv)
    (compIso ((D.chartOpen C₁ C₂).ι ≫ D.mul) D.trans _ rfl L.obj ≪≫
      evaluateFrame (D.chartLift₁ C₁ C₂) (D.chartLift₁_fac C₁ C₂) C₁.frame)
    (evaluateFrame (D.chartLift₂ C₁ C₂) (D.chartLift₂_fac C₁ C₂) C₂.frame)

/-- The global unit of `chartRatio`, as a function on `chartOpen`. -/
def chartFunction : Γ(A.X.left, D.chartOpen C₁ C₂) :=
  (D.chartOpen C₁ C₂).topIso.hom (structureAutScalar (D.chartRatio pres C₁ C₂) : Γ((D.chartOpen C₁ C₂).toScheme, ⊤))

/-- On `chartOpen`, `value` is a quotient of coordinates of the chart generators by the
value of `chartFunction`. -/
theorem value_eq_chart (z : Fin u.dimension → ℂ) (hz : u.expPoint z ∈ D.chartOpen C₁ C₂) :
    D.value hc pres z = c.coord C₁.U C₁.gen (D.n • z + D.shift) /
        (complexLocalValue A (u.exp z) (D.chartOpen C₁ C₂) (D.chartFunction pres C₁ C₂) *
          c.coord C₂.U C₂.gen (D.n • z)) ∧
      complexLocalValue A (u.exp z) (D.chartOpen C₁ C₂) (D.chartFunction pres C₁ C₂) ≠ 0 ∧
      c.coord C₂.U C₂.gen (D.n • z) ≠ 0 := by
  let V := D.chartOpen C₁ C₂
  let P := (u.exp z).toMul.left
  let q := (u.exp (D.n • z)).toMul.left
  have hr : Set.range P ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hsub : Subsingleton (PrimeSpectrum ℂ) := inferInstance
    obtain rfl : x = IsLocalRing.closedPoint ℂ := hsub.elim _ _
    exact hz
  let a := IsOpenImmersion.lift V.ι P hr
  have ha : a ≫ V.ι = P := IsOpenImmersion.lift_fac _ _ _
  have hp : a ≫ (V.ι ≫ D.mul) = q := by
    rw [← Category.assoc, ha]
    exact D.mul_point z
  have hz₁ : a ≫ ((V.ι ≫ D.mul) ≫ D.trans) = q ≫ D.trans := by
    rw [← Category.assoc, hp]
  have h₁ : (a ≫ D.chartLift₁ C₁ C₂) ≫ C₁.U.ι = q ≫ D.trans := by
    rw [Category.assoc, chartLift₁_fac, hz₁]
  have h₂ : (a ≫ D.chartLift₂ C₁ C₂) ≫ C₂.U.ι = q := by
    rw [Category.assoc, chartLift₂_fac, hp]
  let Φ₁ := evaluateFrame (a ≫ D.chartLift₁ C₁ C₂) h₁ C₁.frame
  let Φ₂ := evaluateFrame (a ≫ D.chartLift₂ C₁ C₂) h₂ C₂.frame
  have hg : structureAutPullback a (D.chartRatio pres C₁ C₂) =
      tensorFrameRatio pres D.Θ q (evaluateFrame P (D.mul_point z) D.triv)
        (compIso q D.trans _ rfl L.obj ≪≫ Φ₁) Φ₂ := by
    rw [chartRatio, tensorFrameRatio_pullback pres D.Θ a hp,
      evaluateFrame_iterate_eq a V.ι ha rfl hp (D.mul_point z),
      evaluateFrame_compIso a rfl hp rfl hz₁,
      evaluateFrame_iterate a (D.chartLift₁ C₁ C₂) (D.chartLift₁_fac C₁ C₂) hz₁ h₁,
      evaluateFrame_iterate a (D.chartLift₂ C₁ C₂) (D.chartLift₂_fac C₁ C₂) hp h₂]
  obtain ⟨e₁, -⟩ := frameCoord_evaluateFrame u hc C₁ (D.n • z + D.shift)
    (a ≫ D.chartLift₁ C₁ C₂) h₁ (D.trans_point _).symm
  obtain ⟨e₂, n₂⟩ := frameCoord_evaluateFrame u hc C₂ (D.n • z) (a ≫ D.chartLift₂ C₁ C₂) h₂ rfl
  have htop : ⊤ ≤ (a ≫ V.ι) ⁻¹ᵁ V :=
    top_le_preimage_of_mem _ (a (IsLocalRing.closedPoint ℂ)).2
  have hval : complexLocalValue A (u.exp z) V (D.chartFunction pres C₁ C₂) =
      autValue (structureAutPullback a (D.chartRatio pres C₁ C₂)) := by
    rw [complexLocalValue_eq_appLE_of_eq (u.exp z) ha.symm V _ htop, chartFunction,
      appLE_comp_ι_topIso, autValue_pullback]
  refine ⟨?_, hval ▸ autValue_ne_zero _, n₂⟩
  rw [hval, hg, value, pointValue,
    ratioCoord_frames u hc pres D.Θ D.shift rfl (D.n • z) _ _ Φ₁ _ Φ₂, ratioCoord, e₁, e₂]

end Chart

/-- `value` is holomorphic. -/
theorem differentiable_value : Differentiable ℂ (D.value hc pres) := by
  intro z₀
  let q₀ := (u.exp (D.n • z₀)).toMul.left
  obtain ⟨C₁, hC₁⟩ := exists_moduleChart L ((q₀ ≫ D.trans) (IsLocalRing.closedPoint ℂ))
  obtain ⟨C₂, hC₂⟩ := exists_moduleChart L (q₀ (IsLocalRing.closedPoint ℂ))
  let V := D.chartOpen C₁ C₂
  have hz₀ : u.expPoint z₀ ∈ V := by
    refine ⟨?_, ?_⟩
    · change ((u.exp z₀).toMul.left ≫ D.mul) (IsLocalRing.closedPoint ℂ) ∈ C₂.U
      rw [D.mul_point]
      exact hC₂
    · change ((u.exp z₀).toMul.left ≫ D.mul ≫ D.trans) (IsLocalRing.closedPoint ℂ) ∈ C₁.U
      rw [← Category.assoc, D.mul_point]
      exact hC₁
  obtain ⟨-, hg₀, hf₀⟩ := D.value_eq_chart hc pres C₁ C₂ z₀ hz₀
  have hmem₁ : u.expPoint (D.n • z₀ + D.shift) ∈ C₁.U := by
    change (u.exp (D.n • z₀ + D.shift)).toMul.left (IsLocalRing.closedPoint ℂ) ∈ C₁.U
    rw [← D.trans_point]
    exact hC₁
  have hev : ∀ᶠ z in 𝓝 z₀, u.expPoint z ∈ V := by
    have hcont : ContinuousAt (fun z => complexLocalValue A (u.exp z) V 1) z₀ :=
      (u.analyticAt z₀ V 1 hz₀).continuousAt
    have h1 : complexLocalValue A (u.exp z₀) V 1 ≠ 0 := by
      rw [complexLocalValue_eq_appLE (u.exp z₀) V 1 (top_le_preimage_of_mem _ hz₀), map_one,
        map_one]
      exact one_ne_zero
    filter_upwards [hcont.eventually_ne h1] with z hz
    by_contra hn
    exact hz (by rw [complexLocalValue, dite_eq_right hn])
  have hlin : Differentiable ℂ (fun z : Fin u.dimension → ℂ => D.n • z) := by fun_prop
  have hd₁ : DifferentiableAt ℂ (fun z => c.coord C₁.U C₁.gen (D.n • z + D.shift)) z₀ :=
    (c.analyticAt C₁.U C₁.gen _ hmem₁).differentiableAt.comp z₀ ((hlin z₀).add_const _)
  have hd₂ : DifferentiableAt ℂ (fun z => c.coord C₂.U C₂.gen (D.n • z)) z₀ :=
    (c.analyticAt C₂.U C₂.gen _ hC₂).differentiableAt.comp z₀ (hlin z₀)
  have hd₃ : DifferentiableAt ℂ
      (fun z => complexLocalValue A (u.exp z) V (D.chartFunction pres C₁ C₂)) z₀ :=
    (u.analyticAt z₀ V _ hz₀).differentiableAt
  have hden : DifferentiableAt ℂ (fun z => complexLocalValue A (u.exp z) V
      (D.chartFunction pres C₁ C₂) * c.coord C₂.U C₂.gen (D.n • z)) z₀ := hd₃.mul hd₂
  have hq : DifferentiableAt ℂ (fun z => c.coord C₁.U C₁.gen (D.n • z + D.shift) *
      (complexLocalValue A (u.exp z) V (D.chartFunction pres C₁ C₂) *
        c.coord C₂.U C₂.gen (D.n • z))⁻¹) z₀ :=
    hd₁.fun_mul (hden.fun_inv (by exact mul_ne_zero hg₀ hf₀))
  exact hq.congr_of_eventuallyEq
    (hev.mono fun z hz => (D.value_eq_chart hc pres C₁ C₂ z hz).1.trans (div_eq_mul_inv _ _))

/-- If `n y' = y` for a period `y`, then `value z · exp(-π H(z, y))` is a periodic entire
function, hence constant: `value z = value 0 · exp(π H(z, y))`. -/
theorem value_eq_mul_exp (y : u.periodLattice)
    (hy : D.n • D.shift = (y : Fin u.dimension → ℂ)) (z : Fin u.dimension → ℂ) :
    D.value hc pres z = D.value hc pres 0 *
      Complex.exp ((Real.pi : ℂ) * appellHumbertHermitian F.realForm z y) := by
  let G : (Fin u.dimension → ℂ) → ℂ := fun z =>
    D.value hc pres z * Complex.exp (-((Real.pi : ℂ) * appellHumbertHermitian F.realForm z y))
  have hG : Differentiable ℂ G :=
    (D.differentiable_value hc pres).mul
      (((differentiable_appellHumbertHermitian_left F.realForm y).const_mul _).neg.cexp)
  have hper : ∀ (z : Fin u.dimension → ℂ) (l : u.periodLattice), G (z + l) = G z := by
    intro z l
    have h₁ : appellHumbertHermitian F.realForm D.shift
        ((D.n • l : u.periodLattice) : Fin u.dimension → ℂ) =
        appellHumbertHermitian F.realForm y l := by
      rw [show ((D.n • l : u.periodLattice) : Fin u.dimension → ℂ) =
          D.n • (l : Fin u.dimension → ℂ) from rfl, appellHumbertHermitian_nsmul_right,
        ← appellHumbertHermitian_nsmul_left, hy]
    have h₂ := appellHumbertHermitian_sub_swap F.realForm F.alternating F.complex_invariant
      (y : Fin u.dimension → ℂ) l
    rw [F.integral_agreement, Complex.ofReal_intCast] at h₂
    have h₃ : Complex.exp (((F.integralForm y l : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I _
    simp only [G]
    rw [D.value_add_period hc pres, h₁, appellHumbertHermitian_add_left, mul_assoc,
      ← Complex.exp_add]
    calc D.value hc pres z * Complex.exp ((Real.pi : ℂ) * appellHumbertHermitian F.realForm y l +
          -((Real.pi : ℂ) * (appellHumbertHermitian F.realForm z y +
            appellHumbertHermitian F.realForm l y)))
        = D.value hc pres z *
            (Complex.exp (-((Real.pi : ℂ) * appellHumbertHermitian F.realForm z y)) *
              Complex.exp (((F.integralForm y l : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) := by
          rw [← Complex.exp_add]
          congr 2
          linear_combination (Real.pi : ℂ) * h₂
      _ = _ := by rw [h₃, mul_one]
  have := u.discrete
  have := u.full
  have hz := eq_of_differentiable_of_periodic u.periodLattice hG hper z 0
  simp only [G, appellHumbertHermitian_zero_left, mul_zero, neg_zero, Complex.exp_zero,
    mul_one] at hz
  rw [← hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Over two points `a₀ = exp 0` and `a₁ = exp x'` with `n x' = x` a period, both mapped by
the multiplication to the origin, the comparison of the two evaluations of the
trivialization of `m^* N` multiplies `value x'` to `value 0 · exp(π H(y', x))`. -/
theorem value_mul_autValue (x : u.periodLattice) (x' : Fin u.dimension → ℂ)
    (hx : D.n • x' = (x : Fin u.dimension → ℂ))
    (h : (u.exp 0).toMul.left ≫ D.mul = (u.exp x').toMul.left ≫ D.mul) :
    D.value hc pres x' * autValue (equalCompositeUnitAut D.mul (u.exp 0).toMul.left
        (u.exp x').toMul.left h D.triv) =
      D.value hc pres 0 *
        Complex.exp ((Real.pi : ℂ) * appellHumbertHermitian F.realForm D.shift x) := by
  have ha₀ : (u.exp 0).toMul.left ≫ D.mul = (u.exp 0).toMul.left := by
    rw [D.mul_point, smul_zero]
  have hx₀ : (u.exp (D.n • x')).toMul.left = (u.exp 0).toMul.left := by
    rw [hx, ← zero_add (x : Fin u.dimension → ℂ), exp_add_period]
  have ha₁ : (u.exp x').toMul.left ≫ D.mul = (u.exp 0).toMul.left := by
    rw [D.mul_point, hx₀]
  have hθ : equalCompositeUnitAut D.mul (u.exp 0).toMul.left (u.exp x').toMul.left h D.triv =
      (evaluateFrame _ ha₀ D.triv).symm ≪≫ evaluateFrame _ ha₁ D.triv :=
    equalCompositeUnitAut_eq_evaluateFrames _ _ ha₀ ha₁ D.triv
  have hν : evaluateFrame _ ha₁ D.triv = evaluateFrame _ ha₀ D.triv ≪≫
      equalCompositeUnitAut D.mul (u.exp 0).toMul.left (u.exp x').toMul.left h D.triv := by
    rw [hθ, Iso.self_symm_id_assoc]
  have e₀ : D.value hc pres 0 = D.pointValue hc pres (u.exp 0).toMul.left _ ha₀ 0 :=
    D.pointValue_congr hc pres _ _ rfl (by rw [smul_zero]) (smul_zero _)
  have e₁ : D.value hc pres x' = D.pointValue hc pres (u.exp x').toMul.left _ ha₁
      (0 + (x : Fin u.dimension → ℂ)) :=
    D.pointValue_congr hc pres _ _ rfl hx₀ (by rw [hx, zero_add])
  rw [e₀, e₁, pointValue, pointValue, hν, ratioCoord_trans_left, ratioCoord_add_period,
    div_mul_cancel₀ _ (autValue_ne_zero _)]

end TranslationComparisonData

/-- Multiplication by `n` on complex points of the form `exp z`. -/
lemma exp_comp_multiplication {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
    (n : ℕ) (z : Fin u.dimension → ℂ) :
    (u.exp z).toMul.left ≫ (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom.left =
      (u.exp (n • z)).toMul.left := by
  have : IsCommMonObj A.toGrp.X := inferInstanceAs (IsCommMonObj A.X)
  rw [← Over.comp_left, GroupScheme.PowerImage.points_multiplication_nat n complexTest,
    map_nsmul, toMul_nsmul]

/-- Translation by `exp y'` on complex points of the form `exp w`. -/
lemma exp_comp_complexTranslation {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
    (y' w : Fin u.dimension → ℂ) :
    (u.exp w).toMul.left ≫ complexTranslation (u.exp y').toMul =
      (u.exp (w + y')).toMul.left := by
  rw [point_comp_complexTranslation, ← toMul_add, ← map_add, add_comm y' w]

/-- **Mumford §24, Theorem 1 (finite Weil values).** With the sign `σ = -1`, the finite Weil
values of the Mumford homomorphism of a line bundle with Appell–Humbert data `(F, α)` are
`exp(-2π i / n) ^ E(x, y)`, where `E` is the integral form of `F`. Ampleness is not used. -/
theorem complexAppellHumbertWeil : ComplexAppellHumbertWeilStatement := by
  refine ⟨-1, Or.inr rfl, ?_⟩
  intro P A u W L _ F α c hc n hn x y
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsmul : ∀ v : Fin u.dimension → ℂ, n • ((n : ℂ)⁻¹ • v) = v := fun v => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  obtain ⟨x', hx', hX⟩ : ∃ x' : Fin u.dimension → ℂ, n • x' = (x : Fin u.dimension → ℂ) ∧
      (u.periodTorsionMap n hn x).toMul.val = (u.exp x').toMul := ⟨_, hsmul _, rfl⟩
  obtain ⟨y', hy', hY⟩ : ∃ y' : Fin u.dimension → ℂ, n • y' = (y : Fin u.dimension → ℂ) ∧
      (u.periodTorsionMap n hn y).toMul.val = (u.exp y').toMul := ⟨_, hsmul _, rfl⟩
  obtain ⟨N, hN⟩ := exists_translationDifference P L (u.periodTorsionMap n hn y).toMul.val
  obtain ⟨e⟩ := nonempty_dualPointFamily_iso P W L u n hn y N hN
  obtain ⟨triv⟩ := nonempty_multiplication_trivialization P W L n (u.periodTorsionMap n hn y) N hN
  have hΘ : LineBundle.isoClass P.preservation
      ((LineBundle.pullback (complexTranslation (u.periodTorsionMap n hn y).toMul.val)).obj L) =
      LineBundle.isoClass P.preservation (LineBundle.tensor P.preservation N L) := by
    rw [← LineBundle.pullbackHom_isoClass, LineBundle.isoClass_tensor, hN, inv_mul_cancel_right]
  obtain ⟨Θ⟩ := LineBundle.isoClass_eq_iff.mp hΘ
  let D : TranslationComparisonData u L :=
    { n := n
      shift := y'
      mul := (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom.left
      trans := complexTranslation (u.periodTorsionMap n hn y).toMul.val
      mul_point := exp_comp_multiplication u n
      trans_point := fun w => by rw [hY]; exact exp_comp_complexTranslation u y' w
      N := N.obj
      Θ := (LineBundle.forget _).mapIso Θ
      triv := triv }
  have h : (u.exp 0).toMul.left ≫ (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom.left =
      (u.exp x').toMul.left ≫ (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom.left := by
    rw [exp_comp_multiplication, exp_comp_multiplication, smul_zero, hx',
      ← zero_add (x : Fin u.dimension → ℂ), TranslationComparisonData.exp_add_period]
  have h1 : (1 : complexTest ⟶ A.X).left = (u.exp 0).toMul.left := by
    rw [map_zero, toMul_zero]
  have hXl : (u.periodTorsionMap n hn x).toMul.val.left = (u.exp x').toMul.left := by
    rw [hX]
  have h₁ : (1 : complexTest ⟶ A.X).left ≫
      (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom.left =
      (u.periodTorsionMap n hn x).toMul.val.left ≫
        (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom.left := by
    rw [h1, hXl]
    exact h
  have hL₀ := levelWeil_eq_unitAut P W (lineBundleMumford P A W L) n
    (u.periodTorsionMap n hn x) (u.periodTorsionMap n hn y) e triv h₁
  have hL := congrArg (fun s => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (Units.val s)) hL₀
  refine hL.trans ?_
  change autValue _ = _
  rw [equalCompositeUnitAut_congr _ h1 hXl h₁ h triv]
  have hB : D.value hc P.preservation x' * autValue (equalCompositeUnitAut
      (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom.left (u.exp 0).toMul.left
      (u.exp x').toMul.left h triv) = D.value hc P.preservation 0 *
        Complex.exp ((Real.pi : ℂ) * appellHumbertHermitian F.realForm y' x) :=
    D.value_mul_autValue hc P.preservation x x' hx' h
  have hA : D.value hc P.preservation x' = D.value hc P.preservation 0 *
      Complex.exp ((Real.pi : ℂ) * appellHumbertHermitian F.realForm x' y) :=
    D.value_eq_mul_exp hc P.preservation y hy' x'
  rw [hA, mul_assoc] at hB
  have hB' := mul_left_cancel₀ (D.value_ne_zero hc P.preservation 0) hB
  have hWv : autValue (equalCompositeUnitAut
      (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom.left (u.exp 0).toMul.left
      (u.exp x').toMul.left h triv) =
      Complex.exp ((Real.pi : ℂ) * appellHumbertHermitian F.realForm y' x -
        (Real.pi : ℂ) * appellHumbertHermitian F.realForm x' y) := by
    rw [Complex.exp_sub, eq_div_iff (Complex.exp_ne_zero _), ← hB', mul_comm]
  rw [hWv, ← Complex.exp_int_mul]
  congr 1
  have h₂ := appellHumbertHermitian_sub_swap F.realForm F.alternating F.complex_invariant
    (y : Fin u.dimension → ℂ) x
  rw [← LinearMap.BilinForm.IsAlt.neg_eq F.alternating, F.integral_agreement] at h₂
  have e₁ : appellHumbertHermitian F.realForm y' x = appellHumbertHermitian F.realForm y x' := by
    rw [← hx', appellHumbertHermitian_nsmul_right, ← appellHumbertHermitian_nsmul_left, hy']
  have e₂ : (n : ℂ) * (appellHumbertHermitian F.realForm y x' -
      appellHumbertHermitian F.realForm x' y) =
      appellHumbertHermitian F.realForm y x - appellHumbertHermitian F.realForm x y := by
    rw [mul_sub, ← appellHumbertHermitian_nsmul_right, ← appellHumbertHermitian_nsmul_left, hx']
  have e₃ : appellHumbertHermitian F.realForm y x' - appellHumbertHermitian F.realForm x' y =
      (appellHumbertHermitian F.realForm y x - appellHumbertHermitian F.realForm x y) / n := by
    rw [← e₂]
    field_simp
  rw [e₁, ← mul_sub, e₃, h₂]
  push_cast
  ring

end Langlands.AbelianScheme
