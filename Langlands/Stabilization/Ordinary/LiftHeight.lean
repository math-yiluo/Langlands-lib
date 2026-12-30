import Langlands.Stabilization.Geometric.CentralHeightLift
import Langlands.Stabilization.Ordinary.LiftPlots
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Projection

/-! # Extension across the central height condition -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.Ordinary.RationalTest Set Filter Topology
open scoped CategoryTheory.MonObj Manifold ContDiff Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Stabilization.Ordinary.RealizedTests.Lift

attribute [local instance] Component.pointTopology component_group GeometricTests.partTopology

variable {X : Type} [Group X] [TopologicalSpace X] {D : Subgroup X}

/-- A system of real coordinates cutting out a subgroup, with central corrections
that recover the same coordinates on the image. -/
structure Split (D : Subgroup X) where
  n : ℕ
  h : X →* Multiplicative (Fin n → ℝ)
  hc : Continuous h
  ker : ∀ x, h x = 1 ↔ x ∈ D
  s : Multiplicative (Fin n → ℝ) →* X
  sc : Continuous s
  central : ∀ a x, s a * x = x * s a
  section_h : ∀ x, h (s (h x)) = h x

namespace Split
variable (S : Split D)

include S in
/-- A real vector space has no nontrivial compact subgroups. -/
theorem compact_le (K : Subgroup X) (hc : IsCompact (K : Set X)) : K ≤ D := by
  intro x hx
  apply (S.ker x).mp
  apply Multiplicative.toAdd.injective
  funext i
  let t := fun y => (S.h y).toAdd i
  have ht : Continuous t := (continuous_apply i).comp (continuous_toAdd.comp S.hc)
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨1,K.one_mem⟩ ht.continuousOn
  have h1 : t (y * x) ≤ t y := hm (K.mul_mem hy hx)
  have h2 : t (y * x⁻¹) ≤ t y := hm (K.mul_mem hy (K.inv_mem hx))
  simp only [t,map_mul,map_inv,toAdd_mul,toAdd_inv,Pi.add_apply,Pi.neg_apply] at h1 h2
  change (S.h x).toAdd i = 0
  linarith

/-- Retraction by the inverse split component in the complementary directions. -/
def retract : X →* D where
  toFun x := ⟨x * S.s (S.h x)⁻¹, (S.ker _).mp (by
    rw [map_mul, map_inv, map_inv, S.section_h, mul_inv_cancel])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    change x * y * S.s (S.h (x * y))⁻¹ = x * S.s (S.h x)⁻¹ * (y * S.s (S.h y)⁻¹)
    rw [map_mul, mul_inv, map_mul, ← mul_assoc, ← mul_assoc, mul_assoc x y,
      ← S.central _ y, ← mul_assoc])

@[simp] theorem retract_coe (x : D) : S.retract x.val = x := by
  apply Subtype.ext
  change x.val * S.s (S.h x.val)⁻¹ = x.val
  rw [(S.ker x.val).mpr x.property, inv_one, map_one, mul_one]

theorem continuous_retract [ContinuousMul X] : Continuous S.retract :=
  continuous_induced_rng.mpr (continuous_id.mul (S.sc.comp S.hc.inv))

/-- A compactly supported cutoff in the complementary coordinates, equal to one
at zero. -/
structure Cut where
  b : (Fin S.n → ℝ) → ℂ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  one : b 0 = 1

theorem hasCut : Nonempty S.Cut := by
  obtain ⟨b,_,hc,hs,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (show (Set.univ : Set (Fin S.n → ℝ)) ∈ 𝓝 0 from univ_mem)
  exact ⟨fun x => (b x : ℂ),Complex.ofRealCLM.contDiff.comp hs,
    hc.comp_left (g := Complex.ofReal) (by simp),by simp [he]⟩

variable {S} (b : S.Cut)

/-- Extend a function by a cutoff times its pullback under the retraction. -/
def Cut.extend : (D → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f x := b.b (S.h x).toAdd * f (S.retract x)
  map_add' := by intros; funext x; simp [mul_add]
  map_smul' := by intros; funext x; simp [mul_left_comm]

@[simp] theorem Cut.extend_coe (f : D → ℂ) (x : D) : b.extend f x.val = f x := by
  change b.b (S.h x.val).toAdd * f (S.retract x.val) = f x
  rw [S.retract_coe,(S.ker x.val).mpr x.property,toAdd_one,b.one,one_mul]

theorem Cut.translate (f : D → ℂ) (a c : D) (x : X) :
    b.extend f (a.val * x * c.val) = b.extend (fun y => f (a * y * c)) x := by
  change b.b (S.h (a.val * x * c.val)).toAdd * f (S.retract (a.val * x * c.val)) =
    b.b (S.h x).toAdd * f (a * S.retract x * c)
  rw [map_mul S.h,map_mul S.h,(S.ker a.val).mpr a.property,(S.ker c.val).mpr c.property,
    one_mul,mul_one,map_mul,map_mul,S.retract_coe,S.retract_coe]

theorem Cut.compact_mod [ContinuousMul X] {T : Type} [Group T] (e : T →* D)
    (f : D → ℂ) (C : Set D) (hc : IsCompact C)
    (hs : ∀ x, f x ≠ 0 → ∃ z, e z * x ∈ C) :
    ∃ L : Set X, IsCompact L ∧ ∀ x, b.extend f x ≠ 0 → ∃ z, (e z).val * x ∈ L := by
  let q := fun p : D × (Fin S.n → ℝ) => p.1.val * S.s (Multiplicative.ofAdd p.2)
  have hq : Continuous q := (continuous_subtype_val.comp continuous_fst).mul
    (S.sc.comp (continuous_ofAdd.comp continuous_snd))
  refine ⟨_,(hc.prod b.compact).image hq,fun x hx => ?_⟩
  change b.b (S.h x).toAdd * f (S.retract x) ≠ 0 at hx
  obtain ⟨z,hz⟩ := hs _ (right_ne_zero_of_mul hx)
  refine ⟨z,(e z * S.retract x,(S.h x).toAdd),⟨hz,subset_closure (left_ne_zero_of_mul hx)⟩,?_⟩
  change (e z).val * (x * S.s (S.h x)⁻¹) * S.s (S.h x) = _
  rw [map_inv,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]

end Split

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {V : Finset (Place F)}
  {Z : GlobalCentralTorus G}

private theorem fullSection (i : G.Index) (ha : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    ∃ s : Multiplicative (RealCharacterDual F (G.component i).G) →*
      G.ComponentPoints V (G.indices V i), Continuous s ∧
      (∀ a x, s a * x = x * s a) ∧ ∀ a, G.height V i (s a) = a := by
  let M := (G.component i).G
  let := component_affine (G.component i)
  have hM := (G.component i).reductive
  have : Smooth M.X.hom := hM.smooth
  obtain ⟨A,j,hj⟩ := exists_isSplitComponent M
  obtain ⟨I,hI,⟨e⟩⟩ := hj.1.1.1
  have := Fintype.ofFinite I
  have := characterRestrictionFiniteIndexStatement F M hM A j hj
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM hj
  let t := PositiveRealTorus.logSection F M A j hi I e
  have hf (a) (v : FinitePlace F) : atPlace F M (.inr v) (t a) = 1 := by
    let z := (PositiveRealTorus.positiveAmbientLogEquiv F M A j hi I e).symm a
    change atPlace F M (.inr v) (AdelicGroupPoints.map F A.toGrp M j z.val) = 1
    rw [atPlace_map]
    change affinePointsTarget A.toGrp j (placeCompletion F (.inr v)) (atFinitePlace F A.toGrp v z.val) = 1
    rw [PositiveRealTorus.atFinitePlace_intrinsic F A hj.1.1.1]
    exact map_one (affinePointsTarget A.toGrp j (placeCompletion F (.inr v)))
  let s := (G.restrictComponent V i).comp t.toMonoidHom
  have eval (a) (v : V) : ((G.localization v.val).component i).placeEquiv (s a v) =
      atPlace F M v.val (t a) := ((G.localization v.val).component i).placeEquiv.apply_symm_apply _
  refine ⟨s,(G.continuous_restrictComponent V i).comp t.continuous,?_,?_⟩
  · intro a x
    funext v
    let l := ((G.localization v.val).component i).placeEquiv
    apply l.injective
    rw [Pi.mul_apply,Pi.mul_apply,map_mul,map_mul,show l (s a v) = _ from eval a v]
    let z := (PositiveRealTorus.positiveAmbientLogEquiv F M A j hi I e).symm a
    change atPlace F M v.val (AdelicGroupPoints.map F A.toGrp M j z.val) * _ =
      _ * atPlace F M v.val (AdelicGroupPoints.map F A.toGrp M j z.val)
    rw [atPlace_map]
    exact (commute_of_mem_center (hj.1.isCentral _ (atPlace F A.toGrp v.val z.val)) _).eq
  · intro a
    have hh : G.insertComponent V i (s a) = t a := by
      apply ext_atPlace
      intro v
      by_cases hv : v ∈ V
      · rw [G.atPlace_insertComponent V i _ ⟨v,hv⟩]
        exact eval a _
      rw [G.atPlace_insertComponent_of_notMem V i _ hv]
      rcases v with w | w
      · exact (hv (ha w)).elim
      · exact (hf a w).symm
    rw [← G.characterLogHom_insertComponent,MonoidHom.comp_apply,hh]
    exact PositiveRealTorus.characterLogHom_logSection F M A j hi I e a

/-- Project the character logarithm onto a complement of the central directions. -/
theorem exists_split (Z : GlobalCentralTorus G) (j : G.Indices V)
    (ha : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) : Nonempty (Split (Z.domain V j)) := by
  obtain ⟨i,rfl⟩ := G.onto V j
  change Nonempty (Split (Z.domain V (G.indices V i)))
  rw [Z.domain_indices_explicit V i ha]
  let W := RealCharacterDual F (G.component i).G
  let := finiteDimensional_height (G.component i).reductive
  let U : Submodule ℝ W := LinearMap.range (realCharacterDualMap F Z.Z.toGrp (G.component i).G (Z.embed i))
  obtain ⟨P,hP⟩ := U.exists_isCompl
  let d := Module.finrank ℝ W
  let l : W ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ W).equivFun
  let π := P.projection U hP.symm
  let r := l.toLinearMap.comp π
  let h := (r.toAddMonoidHom.toMultiplicative).comp (G.height V i)
  obtain ⟨s,hc,hz,hs⟩ := fullSection i ha
  have hg : Continuous (fun x => (G.height V i x).toAdd) := by
    simp_rw [GlobalKGroup.height_eq_sumHeight,sumHeight]
    exact continuous_finsetSum _ (fun v _ => (G.continuous_localHeight i v.val).comp (continuous_apply v))
  refine ⟨d,h,continuous_ofAdd.comp (r.continuous_of_finiteDimensional.comp hg),?_,
    s.comp l.symm.toAddEquiv.toAddMonoidHom.toMultiplicative,
    hc.comp (continuous_ofAdd.comp (l.symm.toLinearMap.continuous_of_finiteDimensional.comp
      continuous_toAdd)),fun a => hz _,?_⟩
  · intro x
    change Multiplicative.ofAdd (l (π (G.height V i x).toAdd)) = Multiplicative.ofAdd 0 ↔
      (G.height V i x).toAdd ∈ U
    rw [Multiplicative.ofAdd.injective.eq_iff,map_eq_zero_iff _ l.injective]
    exact Submodule.projection_apply_eq_zero_iff hP.symm
  · intro x
    change h (s (Multiplicative.ofAdd (l.symm (l (π (G.height V i x).toAdd))))) = h x
    rw [LinearEquiv.symm_apply_apply]
    refine (congrArg r.toAddMonoidHom.toMultiplicative
      (hs (Multiplicative.ofAdd (π (G.height V i x).toAdd)))).trans ?_
    change Multiplicative.ofAdd (l (π (π (G.height V i x).toAdd))) =
      Multiplicative.ofAdd (l (π (G.height V i x).toAdd))
    exact congrArg (fun u => Multiplicative.ofAdd (l u))
      (Submodule.projection_apply_of_mem_left hP.symm (Submodule.projection_apply_mem hP.symm _))

end Langlands.Stabilization.Ordinary.RealizedTests.Lift
