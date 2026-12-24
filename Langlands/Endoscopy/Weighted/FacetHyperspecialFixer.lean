import Langlands.Endoscopy.Weighted.FacetHyperspecial
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.GroupScheme.IntegralModel.CharacterValuationBound
import Langlands.Geometry.Building.KPZeroNormKernel

/-! # Integral points of the model fix the origin of the test chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] rootsFinite

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K

/-- Integers have nonnegative additive valuation. -/
private theorem addValuation_intCast_nonneg {L : Type*} [Ring L] (v : AddValuation L (WithTop ℝ))
    (n : ℤ) : 0 ≤ v n := by
  induction n using Int.induction_on with
  | zero => rw [Int.cast_zero, AddValuation.map_zero]; exact le_top
  | succ m hm =>
    rw [Int.cast_add, Int.cast_one]
    exact le_trans (le_min hm (AddValuation.map_one v).ge) (AddValuation.map_add _ _ _)
  | pred m hm =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact le_trans (le_min hm ((AddValuation.map_neg v 1).trans (AddValuation.map_one v)).ge)
      (AddValuation.map_add _ _ _)

/-- The zero vector satisfies every depth bound. -/
theorem splitBound_zero_vector (v : ToralPoint D ℚ) (d : ℚ) : C.splitBound v d 0 := by
  constructor <;> intro _ <;> simp

/-- Each depth bound is closed under addition. -/
theorem splitBound_add_vectors {v : ToralPoint D ℚ} {d : ℚ} {X Y : Additive (lieKernel C.G K)}
    (hX : C.splitBound v d X) (hY : C.splitBound v d Y) : C.splitBound v d (X + Y) := by
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · rw [map_add, Prod.fst_add, LinearMap.add_apply]
    exact le_trans (le_min (hX.1 χ) (hY.1 χ)) (AddValuation.map_add _ _ _)
  · rw [map_add, Prod.snd_add, Pi.add_apply]
    exact le_trans (le_min (hX.2 a) (hY.2 a)) (AddValuation.map_add _ _ _)

/-- Each depth bound is closed under finite sums. -/
theorem splitBound_sum {v : ToralPoint D ℚ} {d : ℚ} {J : Type*} (s : Finset J)
    (f : J → Additive (lieKernel C.G K)) (h : ∀ j ∈ s, C.splitBound v d (f j)) :
    C.splitBound v d (∑ j ∈ s, f j) :=
  Finset.sum_induction f (C.splitBound v d) (fun _ _ => C.splitBound_add_vectors)
    (C.splitBound_zero_vector v d) h

/-- At the origin every root depth equals the depth. -/
theorem rootDepth_zero (d : ℚ) (a : R) : rootDepth (0 : ToralPoint D ℚ) d a = d := by
  simp [rootDepth]

/-- A scalar of valuation at least `d` carries the depth-zero box into the
depth-`d` box at the origin. -/
theorem splitBound_smul {d : ℚ} {c : K} (hc : ((d : ℝ) : WithTop ℝ) ≤ ord c)
    {X : Additive (lieKernel C.G K)} (hX : C.splitBound 0 0 X) : C.splitBound 0 d (c • X) := by
  have key : ∀ z : K, (((0 : ℚ) : ℝ) : WithTop ℝ) ≤ ord z →
      ((d : ℝ) : WithTop ℝ) ≤ ord (c * z) := by
    intro z hz
    rw [AddValuation.map_mul]
    have hz' : (0 : WithTop ℝ) ≤ ord z := by simpa using hz
    simpa using add_le_add hc hz'
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · rw [map_smul, Prod.smul_fst, LinearMap.smul_apply, smul_eq_mul]
    exact key _ (hX.1 χ)
  · rw [map_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, rootDepth_zero]
    have h := hX.2 a
    rw [rootDepth_zero] at h
    exact key _ h

/-- A `K`-linear endomorphism that preserves the depth-zero box at the
origin preserves the depth-`d` box at the origin for every rational `d`. -/
theorem splitBound_map_of_zero
    (T : Additive (lieKernel C.G K) →ₗ[K] Additive (lieKernel C.G K))
    (hT : ∀ X, C.splitBound 0 0 X → C.splitBound 0 0 (T X)) {d : ℚ}
    {X : Additive (lieKernel C.G K)} (hX : C.splitBound 0 d X) : C.splitBound 0 d (T X) := by
  classical
  let b := Module.Free.chooseBasis ℤ D.X
  let δ : Module.Free.ChooseBasisIndex ℤ D.X → ToralPoint D K :=
    fun j => (Algebra.linearMap ℤ K).comp (b.coord j)
  set p := C.expand.symm X with hp
  have hX' : X = C.expand p := by simp [hp]
  have hdec : p = (∑ j, p.1 (b j) • (δ j, (0 : R → K))) +
      ∑ a : R, p.2 a • ((0 : ToralPoint D K), (Pi.single a (1 : K) : R → K)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
      simp only [Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
      refine b.ext fun j => ?_
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, δ, LinearMap.comp_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Algebra.linearMap_apply, smul_eq_mul]
      simp [Finsupp.single_apply]
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      simp only [Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
      funext a'
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
  have hδ : ∀ j, C.splitBound 0 0 (C.expand (δ j, 0)) := by
    intro j
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · rw [LinearEquiv.symm_apply_apply]
      simpa [δ] using addValuation_intCast_nonneg ord (b.repr χ j)
    · rw [LinearEquiv.symm_apply_apply]
      simp
  have hε : ∀ a : R, C.splitBound 0 0 (C.expand (0, Pi.single a 1)) := by
    intro a
    refine ⟨fun χ => ?_, fun a' => ?_⟩
    · rw [LinearEquiv.symm_apply_apply]
      simp
    · rw [LinearEquiv.symm_apply_apply, rootDepth_zero]
      by_cases h : a' = a
      · subst h
        simp
      · simp [h]
  rw [hX', hdec, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  refine C.splitBound_add_vectors (C.splitBound_sum _ _ fun j _ => ?_)
    (C.splitBound_sum _ _ fun a _ => ?_)
  · rw [map_smul, map_smul]
    exact C.splitBound_smul (hX.1 (b j)) (hT _ (hδ j))
  · rw [map_smul, map_smul]
    have h := hX.2 a
    rw [rootDepth_zero] at h
    exact C.splitBound_smul h (hT _ (hε a))

theorem geometricAdjoint_inv_apply (g : rationalPoints C.G) (X : Additive (lieKernel C.G K)) :
    C.geometricAdjoint g⁻¹ (C.geometricAdjoint g X) = X := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- At the origin, fixing the whole Lie filtration amounts to height zero
and preservation of the depth-zero box. -/
theorem fixes_zero_iff (g : rationalPoints C.G) :
    C.Fixes 0 g ↔ valuationHeight C.G g = 0 ∧
      ∀ X, C.splitBound 0 0 (C.geometricAdjoint g X) ↔ C.splitBound 0 0 X := by
  rw [C.fixes_iff]
  refine ⟨fun h => ⟨h.1, h.2 0⟩, fun h => ⟨h.1, fun d X => ⟨fun hX => ?_, fun hX => ?_⟩⟩⟩
  · have hinv : ∀ Y, C.splitBound 0 0 Y → C.splitBound 0 0 (C.geometricAdjoint g⁻¹ Y) := by
      intro Y hY
      refine (h.2 _).mp ?_
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      exact hY
    have := C.splitBound_map_of_zero (C.geometricAdjoint g⁻¹) hinv hX
    rwa [C.geometricAdjoint_inv_apply] at this
  · exact C.splitBound_map_of_zero (C.geometricAdjoint g) (fun Y hY => (h.2 Y).mpr hY) hX

end Chart

section Model

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Points of an integral model have height zero. -/
theorem valuationHeight_eq_zero_of_mem_integralPoints
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (M : IntegralModel ↥𝒪[F] F G) {g : rationalPoints G} (hg : g ∈ M.integralPoints) :
    valuationHeight G g = 0 := by
  have h := M.integralPoints_le_characterValuationKernel (v := ValuativeRel.valuation F)
    (fun r => r.property) hg
  rw [Geometry.Building.characterValuationKernel_eq_rationalCommonNormKernel,
    ← Plancherel.rationalCharacterValuation_ker] at h
  ext χ
  simp [valuationHeight, MonoidHom.mem_ker.mp h]

end Model

section Levi

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

local notation "K" => SeparableClosure F

/-- The base change of an integral point preserves the geometric lattice. -/
theorem adjoint_mem_geometricLattice (C : LocalLevi π ρ S) {g : rationalPoints C.G}
    (hg : g ∈ C.B.integralPoints) (X : Additive (lieKernel C.G K)) :
    adjoint C.G K (Lie.affineMap C.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F C.G g)) X
      ∈ C.geometricLattice ↔ X ∈ C.geometricLattice := by
  have forward : ∀ r ∈ C.B.integralPoints, ∀ Y ∈ C.geometricLattice,
      adjoint C.G K (Lie.affineMap C.G (Algebra.ofId F K)
        (AffineWeil.sectionsCoeffEquiv F C.G r)) Y ∈ C.geometricLattice := by
    rintro r hr Y ⟨n, y, c, hy, hc, rfl⟩
    refine ⟨n, fun j => r • y j, c, fun j => (RationalLie.smul_mem_lattice C.B hr (y j)).mpr (hy j),
      hc, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact congrArg (c j • ·) (adjoint_naturality C.G (Algebra.ofId F K)
      (AffineWeil.sectionsCoeffEquiv F C.G r) (y j))
  refine ⟨fun h => ?_, forward g hg X⟩
  have := forward g⁻¹ (C.B.integralPoints.inv_mem hg) _ h
  rwa [← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one,
    map_one, map_one, Module.End.one_apply] at this

/-- Every point of the model fixes the origin of a test chart whose
depth-zero box is the geometric lattice. -/
theorem fixes_zero_of_mem_integralPoints {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hA : ∀ X, e.chart.splitBound 0 0 X ↔ X ∈ C.geometricLattice)
    {g : rationalPoints C.G} (hg : g ∈ C.B.integralPoints) : e.chart.Fixes 0 g := by
  rw [Chart.fixes_zero_iff]
  refine ⟨valuationHeight_eq_zero_of_mem_integralPoints C.B hg, fun X => ?_⟩
  rw [hA, hA]
  exact adjoint_mem_geometricLattice C hg X

/-- If the depth-zero box is the geometric lattice and the geometric lattice
meets the rational Lie algebra in the model lattice, then every point fixing
the origin preserves the model lattice. -/
theorem smul_mem_lattice_of_fixes_zero {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hA : ∀ X, e.chart.splitBound 0 0 X ↔ X ∈ C.geometricLattice)
    (hD : ∀ y, (GeometricLie.extend K C.G y).val ∈ C.geometricLattice ↔
      y ∈ RationalLie.lattice C.B)
    {g : rationalPoints C.G} (hg : e.chart.Fixes 0 g) (y : RationalLie.Space C.G) :
    g • y ∈ RationalLie.lattice C.B ↔ y ∈ RationalLie.lattice C.B := by
  have hext : (GeometricLie.extend K C.G (g • y)).val =
      e.chart.geometricAdjoint g (GeometricLie.extend K C.G y).val :=
    Chart.extend_smul e.chart g y
  rw [← hD, ← hD, hext, ← hA, ← hA]
  exact ((Chart.fixes_zero_iff e.chart g).mp hg).2 _

end Levi

end Langlands.Endoscopy.Weighted.Facet
