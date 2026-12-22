import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.FixerNormBounds
import Langlands.Endoscopy.Weighted.ToralOrbitClosed
import Langlands.BruhatTits.RationalPoints.AdjointEntryBoundednessStatement
import Langlands.Representation.Plancherel.RationalNormKernelTopology
import Langlands.AlgebraicGeometry.PointTopology.AffineBoundedCompactness
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure

/-! # Openness and compactness of full facet fixers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj TensorProduct RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
private local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

attribute [local instance] fixerTopology

local instance fixerLieTop {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    TopologicalSpace (RationalLie.Space H) := moduleTopology F _

local instance fixerRootsFintype : Fintype R := Fintype.ofFinite R

namespace FixerTopology

/-- Lower bounds for the valuation on the separable closure are upper bounds
for the spectral norm. -/
theorem le_ord_iff (c : ℝ) (z : K) :
    ((c : ℝ) : WithTop ℝ) ≤ ord z ↔ ‖z‖ ≤ Real.exp (-(c * LocalField.localLogScale F)) := by
  by_cases hz : z = 0
  · subst hz
    simp [(Real.exp_pos _).le]
  have hc := LocalField.localLogScale_pos F
  have hp := norm_pos_iff.mpr hz
  rw [LocalField.algebraicExtensionAddValuation,
    LocalField.logAdditiveValuation_of_ne_zero _ _ _ hz]
  change ((c : ℝ) : WithTop ℝ) ≤
    ((-Real.log ‖z‖ / LocalField.localLogScale F : ℝ) : WithTop ℝ) ↔ _
  rw [WithTop.coe_le_coe, le_div_iff₀ hc, le_neg, Real.log_le_iff_le_exp hp]

/-- Read toral evaluations on an integral basis, followed by the root entries. -/
def readBasis {n : Type*} (L : Type*) [Field L] (b : Module.Basis n ℤ D.X) :
    (ToralPoint D L × (R → L)) →ₗ[L] (n ⊕ R → L) where
  toFun z := Sum.elim (fun j => z.1 (b j)) z.2
  map_add' _ _ := by funext j; cases j <;> rfl
  map_smul' _ _ := by funext j; cases j <;> rfl

theorem readBasis_injective {n : Type*} (L : Type*) [Field L] (b : Module.Basis n ℤ D.X) :
    Function.Injective (readBasis (R := R) L b) := by
  intro z w h
  exact Prod.ext (b.ext fun j => congrFun h (.inl j)) (funext fun a => congrFun h (.inr a))

/-- Finite coordinates of the geometric Lie algebra in the split expansion of
a chart: toral evaluations on `Module.finBasis ℤ D.X`, then root entries. -/
def coords (C : Chart R P) :
    Additive (lieKernel C.G K) →ₗ[K] (Fin (Module.finrank ℤ D.X) ⊕ R → K) :=
  readBasis K (Module.finBasis ℤ D.X) ∘ₗ C.expand.symm.toLinearMap

theorem coords_injective (C : Chart R P) : Function.Injective (coords C) :=
  (readBasis_injective K _).comp C.expand.symm.injective

variable (F) in
/-- The relative radius of each coordinate: `1` on toral coordinates and
`exp(v(a) s)` on the root `a`, where `s` is the logarithmic scale of `F`. -/
def weight (v : ToralPoint D ℚ) : Fin (Module.finrank ℤ D.X) ⊕ R → ℝ :=
  Sum.elim (fun _ => 1)
    (fun a => Real.exp (((v (D.datum.root a) : ℚ) : ℝ) * LocalField.localLogScale F))

theorem weight_pos (v : ToralPoint D ℚ) (j : Fin (Module.finrank ℤ D.X) ⊕ R) :
    0 < weight F v j := by
  cases j
  · exact one_pos
  · exact Real.exp_pos _

variable (F) in
/-- The radius `exp(-d s)` of the depth `d`. -/
def scale (d : ℚ) : ℝ := Real.exp (-((d : ℝ) * LocalField.localLogScale F))

theorem scale_nonneg (d : ℚ) : 0 ≤ scale F d := (Real.exp_pos _).le

theorem scale_unbounded (t : ℝ) : ∃ d : ℚ, t ≤ scale F d := by
  have hc := LocalField.localLogScale_pos F
  refine ⟨-(⌈t / LocalField.localLogScale F⌉₊ : ℚ), ?_⟩
  rw [scale]
  push_cast
  rw [neg_mul, neg_neg]
  have h1 := Nat.le_ceil (t / LocalField.localLogScale F)
  have h2 := Real.add_one_le_exp ((⌈t / LocalField.localLogScale F⌉₊ : ℝ) *
    LocalField.localLogScale F)
  have h3 : t ≤ (⌈t / LocalField.localLogScale F⌉₊ : ℝ) * LocalField.localLogScale F := by
    rwa [div_le_iff₀ hc] at h1
  linarith

/-- A lower bound on the valuation at the basis characters extends to every
character. -/
theorem le_ord_of_basis (b : Module.Basis (Fin (Module.finrank ℤ D.X)) ℤ D.X) (c : ℝ)
    (H : ToralPoint D K) (h : ∀ j, ((c : ℝ) : WithTop ℝ) ≤ ord (H (b j))) (χ : D.X) :
    ((c : ℝ) : WithTop ℝ) ≤ ord (H χ) := by
  let S : AddSubgroup D.X := {
    carrier := {a | ((c : ℝ) : WithTop ℝ) ≤ ord (H a)}
    zero_mem' := by simp
    add_mem' := by
      intro a e ha he
      simp only [Set.mem_ofPred_eq, map_add]
      exact le_trans (le_min ha he) ((LocalField.algebraicExtensionAddValuation F K).map_add _ _)
    neg_mem' := by
      intro a ha
      simpa [Set.mem_ofPred_eq, map_neg, AddValuation.map_neg] using ha }
  have hs : Submodule.span ℤ (Set.range b) ≤ S.toIntSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact h j
  rw [b.span_eq] at hs
  exact hs (Submodule.mem_top (R := ℤ) (x := χ))

/-- The geometric split bounds are weighted norm bounds in `coords`. -/
theorem splitBound_iff (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ)
    (X : Additive (lieKernel C.G K)) :
    C.splitBound v d X ↔ ∀ j, ‖coords C X j‖ ≤ scale F d * weight F v j := by
  have hroot : ∀ a : R, Real.exp (-(((rootDepth v d a : ℚ) : ℝ) * LocalField.localLogScale F)) =
      scale F d * weight F v (.inr a) := by
    intro a
    rw [scale, weight, Sum.elim_inr, ← Real.exp_add, rootDepth]
    congr 1
    push_cast
    ring
  constructor
  · rintro ⟨ht, hr⟩ (j | a)
    · have := (le_ord_iff _ _).mp (ht (Module.finBasis ℤ D.X j))
      simpa [coords, readBasis, weight, scale] using this
    · have := (le_ord_iff _ _).mp (hr a)
      rw [hroot a] at this
      simpa [coords, readBasis] using this
  · intro h
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · refine le_ord_of_basis (Module.finBasis ℤ D.X) _ _ (fun j => ?_) χ
      have := h (.inl j)
      simp only [coords, readBasis, weight, scale, LinearMap.coe_comp, LinearMap.coe_mk,
        AddHom.coe_mk, Function.comp_apply, LinearEquiv.coe_coe, Sum.elim_inl, mul_one] at this
      exact (le_ord_iff _ _).mpr this
    · have := h (.inr a)
      rw [← hroot a] at this
      exact (le_ord_iff _ _).mpr (by simpa [coords, readBasis] using this)

/-- Valuation height zero is membership in the common norm kernel. -/
theorem valuationHeight_eq_zero_iff (G : GroupScheme (Spec (CommRingCat.of F)))
    (g : rationalPoints G) :
    valuationHeight G g = 0 ↔ g ∈ Plancherel.rationalCommonNormKernel G := by
  rw [Plancherel.mem_rationalCommonNormKernel_iff_valuation]
  constructor
  · intro h χ
    have h' : valuationHeight G g χ = 0 := by rw [h]; rfl
    change -((Int.castAddHom ℝ) ((Plancherel.rationalCharacterValuation G g).toAdd χ)) = 0 at h'
    simpa using h'
  · intro h
    ext χ
    change -((Int.castAddHom ℝ) ((Plancherel.rationalCharacterValuation G g).toAdd χ)) = 0
    rw [h χ]
    simp

/-- The geometric adjoint action is the scalar extension of the rational one. -/
theorem geometricAdjoint_eq (C : Chart R P) (g : rationalPoints C.G)
    (Y : Additive (lieKernel C.G K)) :
    C.geometricAdjoint g Y = Lie.kernelScalarExtension C.G K
      ((adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)).baseChange K
        ((Lie.kernelScalarExtension C.G K).symm Y)) := by
  conv_lhs => rw [← (Lie.kernelScalarExtension C.G K).apply_symm_apply Y]
  exact Lie.kernelScalarExtension_adjoint C.G _ _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The entries of the coordinate adjoint matrix are the coordinates of the
adjoint images of the coordinate basis vectors. -/
theorem adjoint_matrix_apply (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {d : ℕ} (c : Lie.FiniteCoordinates G d) (g : rationalPoints G) (i j : Fin d) :
    ((Lie.adjointRepresentation c).rationalMatrix g : Matrix (Fin d) (Fin d) F) i j =
      Lie.coordinateEquiv c F (g • (Lie.coordinateEquiv c F).symm (Pi.single j 1)) i := by
  have h : Matrix.mulVec ((Lie.adjointRepresentation c).rationalMatrix g : Matrix (Fin d) (Fin d) F)
      (Lie.coordinateEquiv c F ((Lie.coordinateEquiv c F).symm (Pi.single j 1))) =
      Lie.coordinateEquiv c F (g • (Lie.coordinateEquiv c F).symm (Pi.single j 1)) := by
    rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix]
    exact Lie.adjointRepresentation_affineAction c (CommAlgCat.of (CommRingCat.of F) F)
      (AffineWeil.sectionsCoeffEquiv F G g) _
  rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one] at h
  exact congrFun h i

/-- The basis of the rational Lie algebra dual to finite coordinates. -/
def coordBasis (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {d : ℕ} (c : Lie.FiniteCoordinates G d) :
    Module.Basis (Fin d) F (RationalLie.Space G) :=
  Module.Basis.ofEquivFun (Lie.coordinateEquiv c F)

/-- Elements of the full fixer preserve the weighted coordinate bounds of
every depth. -/
theorem fixer_preserves (C : Chart R P) {v : ToralPoint D ℚ} {g : rationalPoints C.G}
    (hg : g ∈ C.fixer v) (d : ℚ) (Y : Additive (lieKernel C.G K))
    (hY : ∀ j, ‖coords C Y j‖ ≤ scale F d * weight F v j) (j : Fin (Module.finrank ℤ D.X) ⊕ R) :
    ‖coords C (Lie.kernelScalarExtension C.G K
      ((adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)).baseChange K
        ((Lie.kernelScalarExtension C.G K).symm Y))) j‖ ≤ scale F d * weight F v j := by
  have h := (((C.fixes_iff v g).mp hg).2 d Y).mpr ((splitBound_iff C v d Y).mpr hY)
  rw [splitBound_iff, geometricAdjoint_eq] at h
  exact h j

theorem scale_add (a b : ℚ) : scale F (a + b) = scale F a * scale F b := by
  rw [scale, scale, scale, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem scale_pos (d : ℚ) : 0 < scale F d := Real.exp_pos _

/-- Near the identity, the geometric adjoint action moves every vector with
weighted coordinate bound `t` by at most `q t` in each weighted coordinate. -/
theorem exists_nhds_diff (C : Chart R P) (v : ToralPoint D ℚ) {q : ℝ} (hq : 0 < q) :
    ∃ U : Set (rationalPoints C.G), IsOpen U ∧ (1 : rationalPoints C.G) ∈ U ∧
      ∀ g ∈ U, ∀ t, 0 ≤ t → ∀ Y : Additive (lieKernel C.G K),
        (∀ j, ‖coords C Y j‖ ≤ t * weight F v j) →
        ∀ j, ‖coords C (C.geometricAdjoint g Y) j - coords C Y j‖ ≤ q * (t * weight F v j) := by
  classical
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  have : ContinuousSMul (rationalPoints C.G) (RationalLie.Space C.G) :=
    RationalLie.adjoint_continuous C.G
  obtain ⟨ε, hε, hdiff⟩ := FixerNormBounds.exists_diff
    (coordBasis C.G (Lie.finiteCoordinates C.G)) (Lie.kernelScalarExtension C.G K) (coords C)
    (coords_injective C) (weight F v) (weight_pos v) hq
  let L : (Fin (Module.finrank ℤ D.X) ⊕ R) → RationalLie.Space C.G →ₗ[F] K := fun j =>
    (LinearMap.proj j : ((Fin (Module.finrank ℤ D.X) ⊕ R) → K) →ₗ[F] K) ∘ₗ
      ((coords C ∘ₗ (Lie.kernelScalarExtension C.G K).toLinearMap).restrictScalars F) ∘ₗ
        TensorProduct.mk F K _ 1
  have hL : ∀ j, Continuous (L j) := fun j => IsModuleTopology.continuous_of_linearMap (L j)
  refine ⟨⋂ k, ⋂ j, {g | ‖L j (g • coordBasis C.G (Lie.finiteCoordinates C.G) k) -
      L j (coordBasis C.G (Lie.finiteCoordinates C.G) k)‖ < ε}, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_norm.comp (((hL j).comp
        (continuous_id.smul continuous_const)).sub continuous_const)) continuous_const
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq, one_smul, sub_self, norm_zero]
    exact fun _ _ => hε
  · intro g hg t ht Y hY j
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hg
    rw [geometricAdjoint_eq]
    refine hdiff (adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)) (fun k j => ?_)
      t ht Y hY j
    have h := (hg k j).le
    rw [← map_sub] at h
    exact h

/-- Full fixers are open: every rational point of valuation height zero
whose adjoint action, and that of its inverse, moves the coordinate basis
little enough preserves every split bound. -/
theorem isOpen_fixer (C : Chart R P) (v : ToralPoint D ℚ) :
    IsOpen (C.fixer v : Set (rationalPoints C.G)) := by
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  have hK : IsNonarchimedean (spectralNorm F (SeparableClosure F)) :=
    isNonarchimedean_spectralNorm
  obtain ⟨U, hU, h1U, hdiff⟩ := exists_nhds_diff C v one_pos
  have hfwd : ∀ g ∈ U, ∀ d X, C.splitBound v d X → C.splitBound v d (C.geometricAdjoint g X) := by
    intro g hg d X hX
    rw [splitBound_iff] at hX ⊢
    intro j
    have h := hdiff g hg _ (scale_nonneg d) X hX j
    rw [one_mul] at h
    calc ‖coords C (C.geometricAdjoint g X) j‖
        = ‖coords C X j + (coords C (C.geometricAdjoint g X) j - coords C X j)‖ := by
          congr 1
          abel
      _ ≤ max ‖coords C X j‖ ‖coords C (C.geometricAdjoint g X) j - coords C X j‖ := hK _ _
      _ ≤ scale F d * weight F v j := max_le (hX j) h
  let N : Set (rationalPoints C.G) :=
    (Plancherel.rationalCommonNormKernel C.G : Set (rationalPoints C.G)) ∩ U ∩
      (fun g => g⁻¹) ⁻¹' U
  have hN : IsOpen N := ((Plancherel.isOpen_rationalCommonNormKernel C.G).inter hU).inter
    (hU.preimage continuous_inv)
  have h1N : (1 : rationalPoints C.G) ∈ N :=
    ⟨⟨(Plancherel.rationalCommonNormKernel C.G).one_mem, h1U⟩, by simpa using h1U⟩
  have hNsub : N ⊆ C.fixer v := by
    rintro g ⟨⟨hk, hg⟩, hg'⟩
    refine (C.fixes_iff v g).mpr ⟨(valuationHeight_eq_zero_iff C.G g).mpr hk,
      fun d X => ⟨fun h => ?_, hfwd g hg d X⟩⟩
    have := hfwd g⁻¹ hg' d _ h
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at this
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hN.mem_nhds h1N) hNsub)

/-- The coordinate adjoint matrices of a full fixer have bounded entries. -/
theorem hasBoundedRationalEntries_fixer (C : Chart R P) (v : ToralPoint D ℚ) :
    (Lie.adjointRepresentation (Lie.finiteCoordinates C.G)).HasBoundedRationalEntries
      (C.fixer v : Set (rationalPoints C.G)) := by
  classical
  obtain ⟨Rb, hR⟩ := FixerNormBounds.exists_bound
    (coordBasis C.G (Lie.finiteCoordinates C.G)) (Lie.kernelScalarExtension C.G K) (coords C)
    (coords_injective C) (weight F v) (weight_pos v) (scale F) scale_unbounded
  intro i j
  obtain ⟨b, hb⟩ := NormedField.exists_lt_norm F (max Rb 1)
  refine ⟨b, ?_, fun g hg => ?_⟩
  · rintro rfl
    rw [norm_zero] at hb
    linarith [le_max_right Rb 1]
  · rw [← Langlands.GaloisCohomology.Local.localNormedField_le_iff_vle, adjoint_matrix_apply]
    have := hR (adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g))
      (fun d Y hY => fixer_preserves C hg d Y hY) j i
    rw [coordBasis, Module.Basis.equivFun_ofEquivFun, Module.Basis.coe_ofEquivFun] at this
    exact this.trans ((le_max_left _ _).trans hb.le)

/-- Full fixers are compact, granted that bounded adjoint matrix entries bound
subgroups of the common norm kernel. -/
theorem isCompact_fixer
    (h : BruhatTits.RationalPoints.AdjointEntryBoundednessStatement.{u})
    (C : Chart R P) (v : ToralPoint D ℚ) :
    IsCompact (C.fixer v : Set (rationalPoints C.G)) := by
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  have hb := h F C.G C.redG _ (Lie.finiteCoordinates C.G) (C.fixer v)
    (fun g hg => (valuationHeight_eq_zero_iff C.G g).mp ((C.fixes_iff v g).mp hg).1)
    (hasBoundedRationalEntries_fixer C v)
  exact (localFieldAffineBoundedCompactness_proof F C.G.X _
    ((C.fixer v).isClosed_of_isOpen (isOpen_fixer C v))).1 hb

end FixerTopology

/-- Full fixers are open and compact, granted that bounded adjoint matrix
entries bound subgroups of the common norm kernel. -/
theorem fixerTopology_of_adjointEntryBoundedness
    (h : BruhatTits.RationalPoints.AdjointEntryBoundednessStatement.{u}) :
    FixerTopologyStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N _ _ _ _ _
  exact ⟨FixerTopology.isOpen_fixer C v, FixerTopology.isCompact_fixer h C v⟩

end Langlands.Endoscopy.Weighted.Facet
