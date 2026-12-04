import Langlands.AbelianScheme.ComplexTorusUniformizationStatement
import Langlands.AbelianScheme.ComplexTorusVarietyStatement
import Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapStatement
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeProducts
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeLocalValues
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Polarized complex tori as abelian schemes, from Riemann's theorem and GAGA -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Set Filter Topology
open scoped Manifold ContDiff CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

attribute [local instance] rationalSchemeTopology

/-- Morphisms out of a smooth scheme over `Spec ℂ` into a separated one are determined by their
values on complex points. -/
theorem hom_ext_of_smooth {Z Y : Over ComplexBase} {n : ℕ}
    (hZ : SmoothOfRelativeDimension n Z.hom) [IsSeparated Y.hom] {f g : Z ⟶ Y}
    (h : ∀ z : RationalPoint ℂ Z, z ≫ f = z ≫ g) : f = g := by
  have : Smooth Z.hom := hZ.smooth
  have : IsReduced Z.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ Z.left Z.hom
  exact GroupScheme.hom_ext_rationalPoints h

/-- The base itself is smooth of relative dimension zero. -/
theorem smoothOfRelativeDimension_unit :
    SmoothOfRelativeDimension 0 (𝟙_ (Over ComplexBase)).hom := by
  change SmoothOfRelativeDimension 0 (𝟙 ComplexBase)
  infer_instance

namespace ComplexTorusUniformization

variable {X : Over ComplexBase} {d : ℕ} {hX : SmoothOfRelativeDimension d X.hom}
  {Λ : Submodule ℤ (Fin d → ℂ)} (u : ComplexTorusUniformization X hX Λ)

/-- A chosen vector over a complex point. -/
def preimage (p : RationalPoint ℂ X) : Fin d → ℂ :=
  Classical.choose (u.surjective p)

theorem toFun_preimage (p : RationalPoint ℂ X) : u.toFun (u.preimage p) = p :=
  Classical.choose_spec (u.surjective p)

/-- Negation transported to the complex points. -/
def negPoint (p : RationalPoint ℂ X) : RationalPoint ℂ X :=
  u.toFun (-u.preimage p)

theorem negPoint_toFun (x : Fin d → ℂ) : u.negPoint (u.toFun x) = u.toFun (-x) := by
  unfold negPoint
  rw [u.eq_iff]
  have h := (u.eq_iff _ _).1 (u.toFun_preimage (u.toFun x))
  have e : -u.preimage (u.toFun x) - -x = -(u.preimage (u.toFun x) - x) := by abel
  rw [e]
  exact Λ.neg_mem h

/-- Addition transported to the complex points of the product. -/
def addPoint (q : RationalPoint ℂ (X ⊗ X)) : RationalPoint ℂ X :=
  u.toFun (u.preimage (q ≫ fst X X) + u.preimage (q ≫ snd X X))

theorem addPoint_eq (q : RationalPoint ℂ (X ⊗ X)) (x y : Fin d → ℂ)
    (hx : u.toFun x = q ≫ fst X X) (hy : u.toFun y = q ≫ snd X X) :
    u.addPoint q = u.toFun (x + y) := by
  unfold addPoint
  rw [u.eq_iff]
  have h₁ := (u.eq_iff _ _).1 ((u.toFun_preimage (q ≫ fst X X)).trans hx.symm)
  have h₂ := (u.eq_iff _ _).1 ((u.toFun_preimage (q ≫ snd X X)).trans hy.symm)
  have e : u.preimage (q ≫ fst X X) + u.preimage (q ≫ snd X X) - (x + y) =
      (u.preimage (q ≫ fst X X) - x) + (u.preimage (q ≫ snd X X) - y) := by abel
  rw [e]
  exact Λ.add_mem h₁ h₂

theorem contMDiff_negPoint :
    letI := smoothSchemePointCharts hX
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω u.negPoint := by
  letI := smoothSchemePointCharts hX
  intro p₀
  obtain ⟨x₀, rfl⟩ := u.surjective p₀
  have l := u.isLocalDiffeomorph x₀
  have hloc : u.negPoint =ᶠ[𝓝 (u.toFun x₀)] fun p => u.toFun (-(l.localInverse p)) := by
    filter_upwards [l.localInverse_eventuallyEq_right] with p hp
    change u.toFun (l.localInverse p) = p at hp
    conv_lhs => rw [← hp]
    exact u.negPoint_toFun _
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hloc
  exact (u.isLocalDiffeomorph.contMDiff _).comp _
    ((contDiff_neg.contMDiff _).comp _ l.contMDiffAt_localInverse)

theorem contMDiff_addPoint :
    letI := smoothSchemePointCharts hX
    letI := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hX hX)
    ContMDiff 𝓘(ℂ, Fin (d + d) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω u.addPoint := by
  letI := smoothSchemePointCharts hX
  letI := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hX hX)
  intro q₀
  obtain ⟨a₀, ha₀⟩ := u.surjective (q₀ ≫ fst X X)
  obtain ⟨b₀, hb₀⟩ := u.surjective (q₀ ≫ snd X X)
  have la := u.isLocalDiffeomorph a₀
  have lb := u.isLocalDiffeomorph b₀
  have hf := contMDiff_rationalSchemePointsMap (smoothOfRelativeDimension_tensor hX hX) hX
    (fst X X)
  have hs := contMDiff_rationalSchemePointsMap (smoothOfRelativeDimension_tensor hX hX) hX
    (snd X X)
  have ea : ∀ᶠ q in 𝓝 q₀, u.toFun (la.localInverse (q ≫ fst X X)) = q ≫ fst X X := by
    have h := la.localInverse_eventuallyEq_right
    rw [ha₀] at h
    exact (hf.continuous.continuousAt (x := q₀)).eventually h
  have eb : ∀ᶠ q in 𝓝 q₀, u.toFun (lb.localInverse (q ≫ snd X X)) = q ≫ snd X X := by
    have h := lb.localInverse_eventuallyEq_right
    rw [hb₀] at h
    exact (hs.continuous.continuousAt (x := q₀)).eventually h
  have hloc : u.addPoint =ᶠ[𝓝 q₀] fun q =>
      u.toFun (la.localInverse (q ≫ fst X X) + lb.localInverse (q ≫ snd X X)) := by
    filter_upwards [ea, eb] with q hqa hqb
    exact u.addPoint_eq q _ _ hqa hqb
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hloc
  have ia := la.contMDiffAt_localInverse
  rw [ha₀] at ia
  have ib := lb.contMDiffAt_localInverse
  rw [hb₀] at ib
  exact (u.isLocalDiffeomorph.contMDiff _).comp _
    ((ia.comp (f := fun q : RationalPoint ℂ (X ⊗ X) => q ≫ fst X X) q₀ (hf q₀)).add
      (ib.comp (f := fun q : RationalPoint ℂ (X ⊗ X) => q ≫ snd X X) q₀ (hs q₀)))

/-- Holomorphic addition is algebraic. -/
theorem exists_addHom (hG : ProperHolomorphicMapAlgebraicityStatement)
    [IsProper X.hom] : ∃ m : X ⊗ X ⟶ X, ∀ x y : Fin d → ℂ,
      lift (u.toFun x) (u.toFun y) ≫ m = u.toFun (x + y) := by
  have hP : IsProper (X ⊗ X).hom := by
    change IsProper (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  obtain ⟨m, hm⟩ := hG (X ⊗ X) X (d + d) d (smoothOfRelativeDimension_tensor hX hX) hX hP
    inferInstance u.addPoint u.contMDiff_addPoint
  refine ⟨m, fun x y => ?_⟩
  rw [hm]
  exact u.addPoint_eq _ x y (lift_fst _ _).symm (lift_snd _ _).symm

/-- Holomorphic negation is algebraic. -/
theorem exists_negHom (hG : ProperHolomorphicMapAlgebraicityStatement)
    [IsProper X.hom] : ∃ i : X ⟶ X, ∀ x : Fin d → ℂ, u.toFun x ≫ i = u.toFun (-x) := by
  obtain ⟨i, hi⟩ := hG X X d d hX hX inferInstance inferInstance u.negPoint u.contMDiff_negPoint
  exact ⟨i, fun x => (hi _).trans (u.negPoint_toFun x)⟩

theorem exists_eq_lift (z : RationalPoint ℂ (X ⊗ X)) :
    ∃ x y : Fin d → ℂ, z = lift (u.toFun x) (u.toFun y) :=
  ⟨u.preimage (z ≫ fst X X), u.preimage (z ≫ snd X X), by
    rw [u.toFun_preimage, u.toFun_preimage, lift_comp_fst_snd]⟩

/-- A complex point of the base is the identity, so it is neutral for composition. -/
theorem unitPoint_comp (f : RationalPoint ℂ (𝟙_ (Over ComplexBase)))
    (w : 𝟙_ (Over ComplexBase) ⟶ X) : f ≫ w = w := by
  have h : f = 𝟙 _ := toUnit_unique _ _
  rw [h]
  exact Category.id_comp w

section GroupLaw

variable (m : X ⊗ X ⟶ X) (hm : ∀ x y : Fin d → ℂ,
    lift (u.toFun x) (u.toFun y) ≫ m = u.toFun (x + y))
  (i : X ⟶ X) (hi : ∀ x : Fin d → ℂ, u.toFun x ≫ i = u.toFun (-x))

/-- The group object structure on `X` with unit `u 0`, multiplication `m` and inverse `i`. -/
@[reducible] def grpObj [IsProper X.hom] : GrpObj X where
  one := u.toFun 0
  mul := m
  one_mul := by
    refine hom_ext_of_smooth (smoothOfRelativeDimension_tensor
      smoothOfRelativeDimension_unit hX) fun z => ?_
    obtain ⟨x, hx⟩ := u.surjective (z ≫ snd _ _)
    have hz : z = lift (z ≫ fst _ _) (u.toFun x) := by rw [hx, lift_comp_fst_snd]
    rw [hz, lift_whiskerRight_assoc, leftUnitor_hom, lift_snd, unitPoint_comp, hm, zero_add]
  mul_one := by
    refine hom_ext_of_smooth (smoothOfRelativeDimension_tensor hX
      smoothOfRelativeDimension_unit) fun z => ?_
    obtain ⟨x, hx⟩ := u.surjective (z ≫ fst _ _)
    have hz : z = lift (u.toFun x) (z ≫ snd _ _) := by rw [hx, lift_comp_fst_snd]
    rw [hz, lift_whiskerLeft_assoc, rightUnitor_hom, lift_fst, unitPoint_comp, hm, add_zero]
  mul_assoc := by
    refine hom_ext_of_smooth (smoothOfRelativeDimension_tensor
      (smoothOfRelativeDimension_tensor hX hX) hX) fun z => ?_
    obtain ⟨x, y, hxy⟩ := u.exists_eq_lift (z ≫ fst _ _)
    obtain ⟨w, hw⟩ := u.surjective (z ≫ snd _ _)
    have hz : z = lift (lift (u.toFun x) (u.toFun y)) (u.toFun w) := by
      rw [← hxy, hw, lift_comp_fst_snd]
    rw [hz, lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc,
      hm, hm, hm, hm, add_assoc]
  inv := i
  left_inv := by
    refine hom_ext_of_smooth hX fun z => ?_
    obtain ⟨x, rfl⟩ := u.surjective z
    rw [comp_lift_assoc, hi, Category.comp_id, hm, neg_add_cancel, ← Category.assoc,
      unitPoint_comp]
  right_inv := by
    refine hom_ext_of_smooth hX fun z => ?_
    obtain ⟨x, rfl⟩ := u.surjective z
    rw [comp_lift_assoc, hi, Category.comp_id, hm, add_neg_cancel, ← Category.assoc,
      unitPoint_comp]

theorem isCommMonObj [IsProper X.hom] :
    letI := u.grpObj m hm i hi
    IsCommMonObj X := by
  letI := u.grpObj m hm i hi
  refine ⟨hom_ext_of_smooth (smoothOfRelativeDimension_tensor hX hX) fun z => ?_⟩
  obtain ⟨x, y, rfl⟩ := u.exists_eq_lift z
  change lift _ _ ≫ (β_ X X).hom ≫ m = lift _ _ ≫ m
  rw [lift_braiding_hom_assoc, hm, hm, add_comm]

end GroupLaw

include u in
/-- The complex points of `X` are connected because they are the image of `ℂ^d`, so the
underlying scheme of `X` is connected. -/
theorem connectedSpace : ConnectedSpace X.left := by
  letI := smoothSchemePointCharts hX
  have hu : Continuous u.toFun := u.isLocalDiffeomorph.contMDiff.continuous
  have hopen : ∀ W : X.left.Opens,
      IsOpen {x : Fin d → ℂ | (u.toFun x).left (IsLocalRing.closedPoint ℂ) ∈ W} := by
    intro W
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact hu.continuousAt.eventually (eventually_mem_open hX W (u.toFun x) hx)
  have hpt : ∀ W : X.left.Opens, (W : Set X.left).Nonempty →
      ∃ x, (u.toFun x).left (IsLocalRing.closedPoint ℂ) ∈ W := by
    rintro W ⟨w, hw⟩
    have : Smooth X.hom := hX.smooth
    have : Nonempty (openOver ℂ X W).left := ⟨⟨w, hw⟩⟩
    have : LocallyOfFiniteType (openOver ℂ X W).hom := by
      change LocallyOfFiniteType (W.ι ≫ X.hom)
      infer_instance
    obtain ⟨q⟩ := GroupScheme.nonempty_rationalPoints (openOver ℂ X W)
    obtain ⟨x, hx⟩ := u.surjective (q ≫ openOverι ℂ X W)
    exact ⟨x, hx ▸ mem_of_openOverι W q⟩
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨(u.toFun 0).left (IsLocalRing.closedPoint ℂ)⟩, fun s hs => ?_⟩
  let T := {x : Fin d → ℂ | (u.toFun x).left (IsLocalRing.closedPoint ℂ) ∈ s}
  have hT : IsClopen T := by
    refine ⟨?_, hopen ⟨s, hs.isOpen⟩⟩
    rw [← isOpen_compl_iff]
    exact hopen ⟨sᶜ, hs.isClosed.isOpen_compl⟩
  rcases isClopen_iff.mp hT with h | h
  · left
    by_contra hne
    obtain ⟨x, hx⟩ := hpt ⟨s, hs.isOpen⟩ (Set.nonempty_iff_ne_empty.mpr hne)
    have hxT : x ∈ T := hx
    rw [h] at hxT
    exact hxT
  · right
    by_contra hne
    obtain ⟨x, hx⟩ := hpt ⟨sᶜ, hs.isClosed.isOpen_compl⟩ (Set.nonempty_compl.mpr hne)
    have hxT : x ∈ T := h ▸ Set.mem_univ x
    exact hx hxT

section AbelianScheme

variable (m : X ⊗ X ⟶ X) (hm : ∀ x y : Fin d → ℂ,
    lift (u.toFun x) (u.toFun y) ≫ m = u.toFun (x + y))
  (i : X ⟶ X) (hi : ∀ x : Fin d → ℂ, u.toFun x ≫ i = u.toFun (-x)) [IsProper X.hom]

/-- The abelian scheme with underlying scheme `X`, unit `u 0`, addition `m` and negation `i`. -/
def toAbelianScheme : AbelianScheme ComplexBase :=
  letI := u.grpObj m hm i hi
  haveI : ConnectedSpace X.left := u.connectedSpace
  { X := X
    grp := u.grpObj m hm i hi
    comm := u.isCommMonObj m hm i hi
    smooth := hX.smooth
    proper := inferInstance
    geometricallyConnected :=
      Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_isAlgClosed X.hom }

/-- The uniformization as an additive map onto the complex points of the abelian scheme. -/
def pointHom : (Fin d → ℂ) →+ ComplexPoints (u.toAbelianScheme m hm i hi) where
  toFun x := Additive.ofMul
    (u.toFun x : GroupScheme.rationalPoints (u.toAbelianScheme m hm i hi).toGrp)
  map_zero' := by
    change Additive.ofMul _ = Additive.ofMul (1 : GroupScheme.rationalPoints _)
    congr 1
  map_add' x y := by
    letI := u.grpObj m hm i hi
    change Additive.ofMul _ = Additive.ofMul (u.toFun x * u.toFun y)
    exact congrArg Additive.ofMul (hm x y).symm

theorem pointHom_apply (x : Fin d → ℂ) :
    (u.pointHom m hm i hi x).toMul = u.toFun x := rfl

end AbelianScheme

end ComplexTorusUniformization

/-- Riemann's theorem in variety form, together with GAGA for holomorphic maps between smooth
proper complex schemes, gives the abelian-scheme uniformization of polarized complex tori. -/
theorem complexTorusUniformization_of_varietyStatement
    (hV : ComplexTorusVarietyStatement) (hG : ProperHolomorphicMapAlgebraicityStatement) :
    ComplexTorusUniformizationStatement := by
  intro d Λ _ _ hR
  obtain ⟨X, hX, hP, ⟨u⟩⟩ := hV d Λ hR
  haveI := hP
  obtain ⟨m, hm⟩ := u.exists_addHom hG
  obtain ⟨i, hi⟩ := u.exists_negHom hG
  refine ⟨u.toAbelianScheme m hm i hi, u.pointHom m hm i hi, ?_, u.surjective, ?_, ?_⟩
  · letI := smoothSchemePointCharts hX
    exact u.isLocalDiffeomorph.contMDiff.continuous
  · intro x
    have e : u.pointHom m hm i hi x = 0 ↔ u.toFun x = u.toFun 0 := by
      rw [← (u.pointHom m hm i hi).map_zero]
      exact ⟨fun h => congrArg Additive.toMul h, fun h => congrArg Additive.ofMul h⟩
    rw [e, u.eq_iff, sub_zero]
  · intro x U a hx
    letI := smoothSchemePointCharts hX
    let f : RationalPoint ℂ X → ℂ := fun p =>
      complexLocalValue (u.toAbelianScheme m hm i hi) (Additive.ofMul p) U a
    have hf : ∀ (p : RationalPoint ℂ X) (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ U),
        f p = Langlands.AlgebraicGeometry.Picard.pointEval X p (X.left.presheaf.germ U _ hp a) := by
      intro p hp
      simp only [f, complexLocalValue]
      split_ifs with h
      · rfl
      · exact absurd hp h
    have h₁ := contMDiffAt_of_pointEval hX U a f hf (u.toFun x) hx
    have h₂ := h₁.comp x (u.isLocalDiffeomorph.contMDiff x)
    exact (contMDiffAt_iff_contDiffAt.mp h₂).analyticAt

end Langlands.AbelianScheme
