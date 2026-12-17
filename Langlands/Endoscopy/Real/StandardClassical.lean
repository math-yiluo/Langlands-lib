import Langlands.Endoscopy.Classical.SplitBC
import Langlands.Endoscopy.Real.RealOuterPacketStatement
import Langlands.Endoscopy.Real.RealOddBlocksStatement

/-! # Simple standard real classical data for AMR, Appendix A -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real

open Weil.Archimedean Parameter

/-- The four cases of AMR §9.1. The rank is `m+1`. The sign of `d` distinguishes
split from nonsplit even orthogonal groups. -/
inductive StandardClassical where
  | bc (b : SplitBC.Family) (m : ℕ)
  | evenSO (m : ℕ) (d : ℝˣ) (r : ℂ) (hr : r ^ 2 = algebraMap ℝ ℂ d.val)

namespace StandardClassical

variable (G : StandardClassical)

def rank : ℕ := match G with
  | .bc _ m | .evenSO m .. => m + 1

def degree : ℕ := match G with
  | .bc b m => SplitBC.size (SplitBC.opposite b) (m + 1)
  | .evenSO m .. => 2 * (m + 1)

/-- Sign of the invariant bilinear forms in the standard image. -/
def parity : ℂ := match G with
  | .bc .oddSO _ => -1
  | _ => 1

/-- The real forms with discrete series in AMR A.1–2. -/
def EqualRank : Prop := match G with
  | .bc .. => True
  | .evenSO m d .. => 0 < (-1 : ℝ) ^ (m + 1) * d.val

def Points : Type := match G with
  | .bc b m => SplitBC.points b (m + 1) ℝ
  | .evenSO m d .. => EvenOrthogonal.special m d

instance pointsGroup : Group G.Points := by cases G <;> unfold Points <;> infer_instance
instance pointsTopology : TopologicalSpace G.Points := by cases G <;> unfold Points <;> infer_instance
instance pointsTopologicalGroup : IsTopologicalGroup G.Points := by
  cases G <;> unfold Points <;> infer_instance

def Dual : Type := match G with
  | .bc b m => SplitBC.dual b (m + 1)
  | .evenSO m .. => EvenOrthogonal.dual m

instance dualGroup : Group G.Dual := by cases G <;> unfold Dual <;> infer_instance

def outer : ℤˣ →* MulAut G.Points := by
  cases G with
  | bc => exact 1
  | evenSO m d => exact EvenOrthogonal.action m d

def dualOuter : ℤˣ →* MulAut G.Dual := by
  cases G with
  | bc => exact 1
  | evenSO m => exact EvenOrthogonal.dualAction m

def discriminant : RealWeil →* ℤˣ := match G with
  | .bc .. => 1
  | .evenSO _ d r hr => realDiscriminant d r hr

def weilAction : RealWeil →* MulAut G.Dual := G.dualOuter.comp G.discriminant

abbrev LGroup := G.Dual ⋊[G.weilAction] RealWeil

/-- The defining representation of the complex dual group. -/
def inclusion : G.Dual →* ComplexGL G.degree := by
  cases G with
  | bc b m => exact SplitBC.standard b (m + 1)
  | evenSO m => exact (orthogonalGL m).comp (EvenOrthogonal.dual m).subtype

/-- The GL coordinate of the standard L-embedding. On the nonsplit component
this includes the reflection in the middle plane. -/
def standard : G.LGroup →* ComplexGL G.degree := by
  cases G with
  | bc b m =>
    exact SemidirectProduct.lift (SplitBC.standard b (m + 1)) 1 (by intro w; ext x; simp; rfl)
  | evenSO m d r hr =>
    exact (orthogonalGL m).comp (EvenOrthogonal.standard m (realDiscriminant d r hr))

/-- The fixed-restriction test of AGIKMS E.4.1 on a proposed GL coordinate. -/
def SameRestriction (ξ : G.LGroup →* ComplexGL G.degree) : Prop :=
  ξ.comp SemidirectProduct.inl = G.inclusion

theorem standard_restriction : G.SameRestriction G.standard := by
  cases G with
  | bc b m =>
    apply MonoidHom.ext
    intro g
    change SplitBC.standard b (m + 1) g * 1 = SplitBC.standard b (m + 1) g
    rw [mul_one]
  | evenSO m d r hr =>
    apply MonoidHom.ext
    intro g
    change orthogonalGL m (g.val * EvenOrthogonal.component m (1 : ℂˣ)
      (realDiscriminant d r hr 1)) = orthogonalGL m g.val
    rw [map_one, map_one, mul_one]

abbrev Section := {φ : RealWeil →* G.LGroup //
  SemidirectProduct.rightHom.comp φ = MonoidHom.id RealWeil}

variable {G}

/-- The standard image, still on the actual Weil group. -/
def image (φ : G.Section) : RealWeil →* ComplexGL G.degree := G.standard.comp φ.val

/-- Dual conjugacy after acting by the specified component on the first section. -/
def Related (φ ψ : G.Section) (a : ℤˣ) : Prop :=
  ∃ h : G.Dual, ∀ w, h * G.dualOuter a (φ.val w).left = (ψ.val w).left * G.weilAction w h

/-- An ordered real parameter, before taking either conjugacy or outer orbits. -/
structure DiscreteParameter (G : StandardClassical) where
  sectionMap : G.Section
  equalRank : G.EqualRank
  finite : Finite ((Subgroup.centralizer (Set.range sectionMap.val)).comap
    (SemidirectProduct.inl : G.Dual →* G.LGroup))
  admissible : IsL (k := .archimedean) (W := RealWeil) (image sectionMap)
  bounded : BoundedOnWeil (image sectionMap)

namespace DiscreteParameter

variable (φ : DiscreteParameter G)

def toGL : LRep .archimedean RealWeil G.degree := ⟨image φ.sectionMap, φ.admissible⟩

theorem tempered : TemperedL φ.toGL := φ.bounded

/-- Does the other component preserve the special conjugacy class? Always true in B and C. -/
def Fixed : Prop := Related φ.sectionMap φ.sectionMap (-1)

/-- The block condition for twisted discreteness. Only the individual blocks are irreducible. -/
def TwistedDiscrete : Prop :=
  ∃ (k : ℕ) (n : Fin k → ℕ) (r : ∀ i, RealWeil →* ComplexGL (n i))
    (e : (Fin G.degree → ℂ) ≃ₗ[ℂ] (∀ i, Fin (n i) → ℂ)),
    (∀ i, 0 < n i ∧ (columnRep (r i)).IsIrreducible ∧
      HasParity (.untwisted RealWeil) (r i) G.parity) ∧
    (∀ i j, i ≠ j → IsEmpty ((columnRep (r i)).Equiv (columnRep (r j)))) ∧
    ∀ w v i, e (columnRep (image φ.sectionMap) w v) i = columnRep (r i) w (e v i)

theorem fixed_bc {b : SplitBC.Family} {m : ℕ} (ψ : DiscreteParameter (.bc b m)) : ψ.Fixed := by
  refine ⟨1, fun w => ?_⟩
  rw [one_mul, map_one, mul_one]
  rfl

theorem fixed_evenSO {m : ℕ} {d : ℝˣ} {r : ℂ} {hr : r ^ 2 = algebraMap ℝ ℂ d.val}
    (ψ : DiscreteParameter (.evenSO m d r hr)) :
    ψ.Fixed ↔ OrthogonalSection.Stable (χ := realDiscriminant d r hr) (m := m) ψ.sectionMap :=
  Iff.rfl

end DiscreteParameter

/-- The even section and the standard matrix realization agree with the orthogonal model. -/
example {m : ℕ} {d : ℝˣ} {r : ℂ} {hr : r ^ 2 = algebraMap ℝ ℂ d.val}
    (φ : OrthogonalSection m (realDiscriminant d r hr)) :
    image (G := .evenSO m d r hr) φ = φ.toGL := rfl

abbrev spTwo : StandardClassical := .bc .sp 0

/-- The three-dimensional image is tempered and necessarily reducible over the real Weil group. -/
theorem spTwo_image (φ : DiscreteParameter spTwo) :
    TemperedL φ.toGL ∧
    (∀ w, image φ.sectionMap w = SplitBC.standard .sp 1 (φ.sectionMap.val w).left) ∧
    ¬ (columnRep (n := 3) (image φ.sectionMap)).IsIrreducible := by
  refine ⟨φ.tempered, fun w => mul_one _, ?_⟩
  intro h
  have he := RealWeil.irreducible_finrank_le_two _ h
  simp at he

end StandardClassical
end Langlands.Endoscopy.Real
