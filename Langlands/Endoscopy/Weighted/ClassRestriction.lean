import Langlands.Endoscopy.Weighted.ClassDescent
import Langlands.Endoscopy.Weighted.InducedRegularProof
import Langlands.Endoscopy.Weighted.UnitRestrictionProof
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

/-! # Restricting an actual row integral after change of representative -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified

open MeasureTheory QuotientIntegration SimultaneousTransfer MulAction _root_.Topology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w t e l s a b i j k z d p

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s}
  {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular}
  {Λ : Type z} {D : SurvivingClasses P j ι} {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}

namespace SurvivingClasses

variable (D : SurvivingClasses P j ι) (q : Σ y, ι y)

abbrev original := (P.sums j).connected (D.label q)

/-- The subgroup at the new point that occurs in the component index. -/
abbrev moved := P.R.space.centralizer (D.ϕ q) ⊓ D.N q.1

/-- Right conjugation transports the connected subgroup of the original
representative onto the one occurring in the descent family. -/
def shift : D.original q ≃ₜ* D.moved q where
  toFun h := ⟨(D.g q)⁻¹ * h.val * D.g q, by
    rw [moved, ← D.connected]
    exact ⟨h.val, h.property, by simp⟩⟩
  invFun t := ⟨D.g q * t.val * (D.g q)⁻¹, by
    obtain ⟨h, hh, he⟩ := (D.connected q).symm.le t.property
    rw [← he]
    change D.g q * ((D.g q)⁻¹ * h * ((D.g q)⁻¹)⁻¹) * (D.g q)⁻¹ ∈ _
    rw [inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
    exact hh⟩
  left_inv h := Subtype.ext (by dsimp; group)
  right_inv h := Subtype.ext (by dsimp; group)
  map_mul' h k := Subtype.ext (by dsimp; group)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end SurvivingClasses

namespace ClassDescent

/-- Height, discriminant and centralizer measures in the regular
presentation, with the subgroup measure transported by conjugation. -/
structure UnitData (C : ClassDescent D W) (q : Σ y, ι y) where
  U : TwistedUnit P.R.space
  hK : U.K = P.R.measure.K
  origin : U.origin ∈ P.R.coset
  L : Type l
  [add : AddCommGroup L]
  [module : Module F L]
  [dim : FiniteDimensional F L]
  σ : L ≃ₗ[F] L
  E : Type e
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  Φ : Finset E
  a : Submodule ℝ E
  height : P.R.G → Finset E → a
  left : ∀ m ∈ P.M, ∀ g, twistedWeight Φ a (height (m * g)) = twistedWeight Φ a (height g)
  right : ∀ g, ∀ κ ∈ U.K, twistedWeight Φ a (height (g * κ)) = twistedWeight Φ a (height g)
  trivial : ∀ h : D.original q, C.ω h = 1
  unit : ∀ κ ∈ U.K, C.ω κ = 1
  original : OrbitMeasure P.R.measure.μ (D.original q)
  moved : OrbitMeasure P.R.measure.μ (D.moved q)
  transport : MeasurePreserving (D.shift q) original.dh moved.dh

attribute [instance] UnitData.add UnitData.module UnitData.dim UnitData.norm UnitData.inner UnitData.fd

namespace UnitData

variable {C : ClassDescent D W} {q : Σ y, ι y} (A : C.UnitData q)

def weight (g : P.R.G) := twistedWeight A.Φ A.a (A.height g)

theorem original_mem (h : D.original q) : h.val ∈ P.M :=
  (componentIndex P.A P.R _ P.M P.split (D.original q)
    (P.abelian j (D.label q)) (P.contains j (D.label q)) P.levi.ge).1
      ((P.sums j).le_full _ h.property)

theorem moved_mem (h : D.moved q) : h.val ∈ P.M := by
  obtain ⟨t, rfl⟩ := (D.shift q).surjective h
  exact P.M.mul_mem (P.M.mul_mem (P.M.inv_mem (D.mem q)) (original_mem t)) (D.mem q)

include A in
theorem moved_trivial (h : D.moved q) : C.ω h = 1 := by
  obtain ⟨t, rfl⟩ := (D.shift q).surjective h
  change C.ω ((D.g q)⁻¹ * t.val * D.g q) = 1
  rw [map_mul, map_mul, map_inv, A.trivial t, mul_one, inv_mul_cancel]

def before (f : P.R.X → ℂ) :=
  twistedIntegrand P.R.space ((P.sums j).δ (D.label q)) (D.original q)
    ((P.sums j).le_full _) C.ω A.trivial f A.weight (fun h => A.left _ (original_mem h))

def after :=
  twistedIntegrand P.R.space (D.ϕ q) (D.moved q) inf_le_left C.ω A.moved_trivial
    (A.U.test P.R.space) A.weight (fun h => A.left _ (moved_mem h))

/-- The distribution is represented by this particular set of heights,
character and measures on all locally constant compactly supported tests. -/
def Realizes : Prop :=
  letI := P.top.topX
  ∀ f : P.R.X → ℂ, IsLocallyConstant f → HasCompactSupport f →
    Integrable (A.before f) A.original.ν ∧
    P.R.J P.R.measure.μ f (P.A.eval (P.index j (D.label q))) =
      (twistedDiscriminantFactor F A.σ : ℂ) * ∫ p, A.before f p ∂A.original.ν

theorem moved_measures :
    UnitQuotientMeasures P.R.space A.U (D.moved q) P.R.measure.μ A.moved.dh A.moved.ν :=
  ⟨A.moved.closed, P.R.measure.haar, A.moved.haar, by rw [A.hK, P.R.measure.volume], A.moved.compat⟩

/-- The inverse character in the integral is the effect of translating
the quotient by the inverse of the conjugating element. -/
theorem move (hP : P.Comparison) (ha : A.Realizes) :
    Integrable A.after A.moved.ν ∧
    C.integral q = (twistedDiscriminantFactor F A.σ : ℂ) * ∫ p, A.after p ∂A.moved.ν := by
  let _ := P.top.topX
  have := P.top.t2
  have := P.top.lc
  have := P.R.measure.haar
  obtain ⟨htest, hlc, hcs⟩ := (unitTest P.A P.R P.top.space).2 A.U A.hK A.origin
  obtain ⟨hi, hJ⟩ := ha _ hlc hcs
  obtain ⟨E, he, _, hp⟩ := conjugateMeasure P.R.G (D.original q) (D.moved q) A.moved.closed
    (D.g q)⁻¹ (D.shift q) (fun h => by rw [inv_inv]; rfl)
    P.R.measure.μ A.original.dh A.moved.dh A.transport A.original.ν A.original.compat
  have hm : MeasurePreserving E.toMeasurableEquiv A.original.ν A.moved.ν :=
    hp A.moved.ν A.moved.compat
  have hfun : A.after ∘ E.toMeasurableEquiv = fun p =>
      (C.ω (D.g q) : ℂ)⁻¹ * A.before (A.U.test P.R.space) p := by
    funext p
    induction p using Quotient.inductionOn with
    | h g =>
      change A.after (E (Quotient.mk _ g)) = _
      rw [he]
      simp only [after, before, twistedIntegrand, descend_mk, ← D.move, ← P.R.space.conj_mul,
        mul_inv_cancel_left, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      rw [show A.weight ((D.g q)⁻¹ * g) = A.weight g from A.left _ (P.M.inv_mem (D.mem q)) _]
      ring
  constructor
  · apply (hm.integrable_comp_emb E.toMeasurableEquiv.measurableEmbedding).mp
    rw [hfun]
    exact hi.const_mul _
  · have heq : P.R.r (P.A.eval (P.index j (D.label q))) =
        (twistedDiscriminantFactor F A.σ : ℂ) *
          ∫ p, A.before (A.U.test P.R.space) p ∂A.original.ν := by
      unfold Ordinary.r
      rw [← htest, hJ]
    rw [ClassDescent.integral, ← hP.integral, heq, ← hm.integral_comp' A.after]
    change _ = _ * ∫ p, (A.after ∘ E.toMeasurableEquiv) p ∂A.original.ν
    rw [hfun, integral_const_mul]
    ring

/-- The test, character and height weight together are constant on right
cosets of the open subgroup. -/
theorem locallyConstant : IsLocallyConstant (fun g =>
    A.U.test P.R.space (P.R.space.conj g (D.ϕ q)) * (C.ω g : ℂ) * A.weight g) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  have h : ∀ᶠ x in 𝓝 g, g⁻¹ * x ∈ A.U.K :=
    (continuous_const.mul continuous_id).continuousAt
      (A.U.isOpen.mem_nhds (by simp))
  filter_upwards [h] with x hx
  have hmul (k : P.R.G) (hk : k ∈ A.U.K) :
      A.U.test P.R.space (P.R.space.conj (g * k) (D.ϕ q)) *
        (C.ω (g * k) : ℂ) * A.weight (g * k) =
      A.U.test P.R.space (P.R.space.conj g (D.ϕ q)) * (C.ω g : ℂ) * A.weight g := by
    rw [P.R.space.conj_mul, A.U.test_conj hk, map_mul, A.unit _ hk, mul_one,
      show A.weight (g * k) = A.weight g from A.right _ _ hk]
  simpa only [mul_inv_cancel_left] using hmul _ hx

end UnitData
end ClassDescent

/-- The integral at a descended point is the restricted integral times
the original discriminant, for the indicated transport of subgroup measures. -/
def ClassRestrictionStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s}
    {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular}
    {Λ : Type z} {D : SurvivingClasses P j ι} {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}
    (C : ClassDescent D W) (q : Σ y, ι y) (A : C.UnitData q), P.Comparison → A.Realizes →
    ∀ {G : Type d} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
      [SecondCountableTopology G] (e : G →* P.R.G), IsClosedEmbedding e →
    ∀ {V : Type p} [MulAction G V] (X : V) (k : Set V)
      (hS : D.moved q = (stabilizer G X).map e)
      (dg : Measure G) [dg.IsHaarMeasure] (m : OrbitMeasure dg (stabilizer G X)),
    dg (A.U.K.comap e : Set G) = 1 →
    A.moved.dh.map Subtype.val = m.dh.map (fun t : stabilizer G X => e t) →
    (∀ g, A.U.test P.R.space (P.R.space.conj g (D.ϕ q)) ≠ 0 →
      ∃ d : G, ∃ κ ∈ A.U.K, g = e d * κ) →
    (∀ d, A.U.test P.R.space (P.R.space.conj (e d) (D.ϕ q)) =
      ActionOrbital.unitTest k (d⁻¹ • X)) →
    C.integral q = (twistedDiscriminantFactor F A.σ : ℂ) *
      ∫ z, ActionOrbital.orbitFunction G X (ActionOrbital.unitTest k) z *
        restrictedWeight e hS C.ω A.moved_trivial A.weight
          (fun h => A.left _ (ClassDescent.UnitData.moved_mem h)) z ∂m.ν

end Langlands.Endoscopy.Weighted.Unramified
