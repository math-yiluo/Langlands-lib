import Langlands.Endoscopy.Weighted.FixedCellMass
import Langlands.Endoscopy.Weighted.TruncatedTwistMass

/-! # Invariant labelling of local twists by measured orbital cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Langlands.GroupoidCardinality Langlands.Ngo.Counting
open Langlands.Ngo.Nonstandard PointFibres
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 260000
universe u v w t

/-- One representative with finite automorphism group per cell. -/
structure OrbitCells (C : Type u) [Category.{v} C] (I : Type t) where
  rep : I → C
  cover : ∀ y, ∃ i, Nonempty (y ⟶ rep i)
  separate : ∀ i j, (rep i ⟶ rep j) → i = j
  positive : ∀ i, 0 < Nat.card (rep i ⟶ rep i)

namespace OrbitCells
variable {C : Type u} [Category.{v} C] [IsGroupoid C] {I : Type t} (A : OrbitCells C I)

theorem index_eq {x : C} {i j : I} (f : x ⟶ A.rep i) (g : x ⟶ A.rep j) : i = j :=
  A.separate i j (inv f ≫ g)

/-- The unique cell of each object. -/
def label : Weight C I where
  val x := (A.cover x).choose
  invariant {x y} f := A.index_eq (A.cover x).choose_spec.some (f ≫ (A.cover y).choose_spec.some)

theorem label_rep (i : I) : A.label.val (A.rep i) = i :=
  A.separate _ _ (A.cover (A.rep i)).choose_spec.some |>.symm

theorem arrow (x : C) : Nonempty (x ⟶ A.rep (A.label.val x)) := (A.cover x).choose_spec

/-- Only the indicated cell contributes to the cardinality of its full fibre. -/
theorem single (i : I) : ∃ h : IsFinite (fibre A.label i).FullSubcategory,
    stableCard h = (1 : ℂ) / Nat.card (A.rep i ⟶ A.rep i) := by
  let F := fibre A.label i
  let r : Unit → F.FullSubcategory := fun _ => ⟨A.rep i,A.label_rep i⟩
  have : IsGroupoid F.FullSubcategory := isGroupoid_of_reflects_iso F.ι
  have cover (y : F.FullSubcategory) : ∃ j, Nonempty (y ≅ r j) := by
    have h := A.arrow y.obj
    rw [show A.label.val y.obj = i from y.property] at h
    exact ⟨(),⟨F.isoMk (asIso h.some)⟩⟩
  have card (j : Unit) : Nat.card (ArrowsTo r (r j)) = Nat.card (A.rep i ⟶ A.rep i) := by
    let e : ArrowsTo r (r j) ≃ (A.rep i ⟶ A.rep i) :=
      { toFun := fun a => a.2.hom
        invFun := fun a => ⟨(), ObjectProperty.homMk a⟩
        left_inv := by rintro ⟨⟨⟩,a⟩; rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  obtain ⟨h,hc⟩ := presentation.{v,u,0,0,0}.1 F.FullSubcategory Unit r cover
    (fun j => Nat.finite_of_card_ne_zero ((card j).trans_ne (A.positive i).ne'))
  refine ⟨h, ?_⟩
  rw [stableCard, hc, Fintype.sum_unique, card ()]

end OrbitCells

namespace LocalLieFamily
open GroupScheme Nonstandard InvariantCut GMFamily MeasureTheory MulAction StableOrbit
open QuotientIntegration ActionOrbital Plancherel
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped ValuativeRel RationalLie CategoryTheory.MonObj
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (x : RegularParameter π ρ S) (χ : LeviClasses (U.y x) → ℂ)
    {P M : Type*} [Group P] [MulAction P M] {σ : P ≃* P} {τ : M ≃ M}
    (he : ∀ h m, τ (h • m) = σ h • τ m) (p : LeviClasses (U.y x) → P)

local notation "X₀" => U.family.data x
local notation "A₀" => U.localCells x χ
local notation "K₀" => U.localCompact x

/-- For a partition by twist classes and rational coset models, the full fibre
at a local Lie chamber cell has mass given by the kernel volume times its
quotient measure. The density restores the measured chamber mass. -/
theorem orbitalCells (hs : U.Standard) (vol : ℝ)
    (hp : ∀ y : TwistedGroupoid σ τ he, ∃! c, twistClass σ τ he (p c) y)
    (hm : ∀ c, IsOrbitalModel σ τ (p c) ((X₀).point c) (K₀).toSubgroup
      (RationalLie.lattice C.B) (X₀).dg vol ((U.family.measures x).ν c)) :
    ∃ T : OrbitCells (TwistedGroupoid σ τ he) (A₀).CellIndex,
      (∀ z, (T.rep z).back.twist = p z.1) ∧
      ∀ z, ∃ h : IsFinite (fibre T.label z).FullSubcategory,
        stableCard h = (vol : ℂ) * ((U.family.measures x).ν z.1).real ((A₀).region z.1 z.2) ∧
        stableCard h * (χ z.1 * (U.halfDensity x : ℂ)) = (vol : ℂ) * (A₀).mass z.1 z.2 := by
  have H (c : LeviClasses (U.y x)) := U.normalizedCosets_normalized x c hs
  have reps (c : LeviClasses (U.y x)) : Nonempty (FixedCell.Representatives he (p c) ((X₀).point c)
      (K₀) (RationalLie.lattice C.B) ((U.family.measures x).ν c) vol) := by
    have := (H c).separated
    have := (H c).second
    exact FixedCell.nonempty he (X₀).dg (H c).group C.B.isCompact_integralPoints_localField (hm c)
  let r := fun c => (reps c).some
  let rep := fun z : (A₀).CellIndex => (r z.1).rep z.2
  have ht (z : (A₀).CellIndex) : (rep z).back.twist = p z.1 := (r z.1).twist z.2
  have hcov (y : TwistedGroupoid σ τ he) : ∃ z, Nonempty (y ⟶ rep z) := by
    obtain ⟨c,hc,_⟩ := hp y
    obtain ⟨i,hi⟩ := (r c).cover y hc
    exact ⟨⟨c,i⟩,hi⟩
  have hsep (z z' : (A₀).CellIndex) (f : rep z ⟶ rep z') : z = z' := by
    have h : (f.hom : P) • (rep z).back = (rep z').back := f.map_val
    have h₁ : twistClass σ τ he (p z.1) (rep z) := ⟨1, by rw [ht]; simp⟩
    have h₂ : twistClass σ τ he (p z'.1) (rep z) :=
      ⟨f.hom,(congrArg TwistedPoint.twist h).trans (ht z')⟩
    have hcc := (hp (rep z)).unique h₁ h₂
    obtain ⟨c,i⟩ := z
    obtain ⟨c',i'⟩ := z'
    change c = c' at hcc
    subst c'
    exact congrArg (Sigma.mk c) ((r c).separate i i' f)
  let T : OrbitCells (TwistedGroupoid σ τ he) (A₀).CellIndex :=
    ⟨rep,hcov,hsep,fun z => (r z.1).positive z.2⟩
  refine ⟨T,ht,fun z => ?_⟩
  obtain ⟨h,hh⟩ := T.single z
  have hv := hh.trans ((r z.1).mass z.2)
  refine ⟨h,hv,?_⟩
  have hd : (U.localBlock x χ).f z.1 ((A₀).sample z.1 z.2) = χ z.1 * (U.halfDensity x : ℂ) :=
    (U.localLabels x χ hs).density z.1 z.2
  rw [HeightBlock.ChamberCells.mass, hd, hv, mul_assoc]
  rfl

/-- With the positive subgroup as kernel, the only remaining density is the
half-discriminant. The kernel volume is stated in the model normalization. -/
theorem positiveOrbitalCells (hs : U.Standard)
    (hw : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (hp : ∀ y : TwistedGroupoid σ τ he, ∃! c, twistClass σ τ he (p c) y)
    (hm : ∀ c, IsOrbitalModel σ τ (p c) ((X₀).point c) (K₀).toSubgroup
      (RationalLie.lattice C.B) (X₀).dg (U.pinnedOrder x : ℝ)⁻¹ ((U.family.measures x).ν c)) :
    ∃ T : OrbitCells (TwistedGroupoid σ τ he) (U.localCells x (U.positiveCoeff x)).CellIndex,
      (∀ z, (T.rep z).back.twist = p z.1) ∧
      ∀ z, ∃ h : IsFinite (fibre T.label z).FullSubcategory,
        stableCard h * (U.halfDensity x : ℂ) = (U.localCells x (U.positiveCoeff x)).mass z.1 z.2 := by
  obtain ⟨T,hT,hc⟩ := U.orbitalCells x (U.positiveCoeff x) he p hs _ hp hm
  refine ⟨T,hT,fun z => ?_⟩
  obtain ⟨h,_,hvol⟩ := hc z
  refine ⟨h, ?_⟩
  rw [U.positiveCoeff_eq_inv x hs hw, Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_left_comm] at hvol
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (U.pinnedOrder_pos x).ne')) hvol

end LocalLieFamily
end Langlands.Endoscopy.Weighted
