import Langlands.Endoscopy.Weighted.ShellIntegral
import Langlands.Endoscopy.Weighted.UnitFaceVanishing

/-! # The full local weight from a single radical shell -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie ActionOrbital GMFamily InvariantCut Classical
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel actualDescentLieTop descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {M : IntegralModel ↥𝒪[F] F G}
    {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}

/-- Transport the shell formula to the original quotient and include
an arbitrary constant class factor. -/
theorem CellRow.Comparison.shell_measureAt {B : CellRow.{u,i,j,k} M χ} {c : B.C}
    {m : B.row.Measures} {z : Space G} (e : B.image c = z)
    (ν : Measure (LeftQuotient (stabilizer (rationalPoints G) z)))
    (A : B.Comparison c m (measureAt e ν)) (hc : ToralCell M χ (B.point c))
    (w : LeftQuotient (stabilizer (rationalPoints G) z) → ℝ)
    (hm : Measurable w) (hn : ∀ q, 0 ≤ w q) {r d : ℝ} (hd : 0 ≤ d) (hr : 1 ≤ r)
    (he : lieDiscriminantFactor F (B.point c) / lieDiscriminantFactor F z = r)
    (hw : ToralCell.ShellWeight M χ (B.point c) (fun g => w (Quotient.mk _ g)) d) (a a' : ℂ) :
    (∫ q, (w q : ℂ) * (a * (a' * orbitFunction (rationalPoints G) z (unitTest (lattice M)) q)) ∂ν) =
      ((d * (1 - r⁻¹) : ℝ) : ℂ) *
        ∫ q, a * (a' * orbitFunction (rationalPoints G) z (unitTest (lattice M)) q) ∂ν := by
  subst z r
  have h := A.integral_shell hc w hm hn hd hr hw
  simp only [← mul_assoc a a']
  simp_rw [mul_left_comm (w _ : ℂ) (a * a'), integral_const_mul]
  exact (congrArg (a * a' * ·) h).trans (mul_left_comm _ _ _)

end RationalLie

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

/-- The local Arthur weight before passage to any stabilizer quotient. -/
def fullWeight (g : rationalPoints C.G) : ℝ :=
  pairedProjectedWeight (relativeFlat e ρ S Set.univ)
    (fun a => (LeviHeight.lift C.P C.L ρ e U.height (-(C.parabolics.chart a).height g)).val)

theorem fullWeight_mul_integral (g k : rationalPoints C.G) (hk : k ∈ C.B.integralPoints) :
    U.fullWeight (g * k) = U.fullWeight g := by
  simp only [fullWeight, LocalParabolic.height_mul_of_mem_integralPoints _ g hk]

theorem fullWeight_levi_mul (m : rationalPoints C.M) (g : rationalPoints C.G) :
    U.fullWeight (rationalPoints.map C.i m * g) = U.fullWeight g := by
  let W := relativeFlat e ρ S Set.univ
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let v := LeviHeight.lift C.P C.L ρ e U.height (-valuationHeight C.M m)
  simp only [fullWeight, pairedProjectedWeight, LocalParabolic.height_mul, neg_add, map_add,
    Submodule.coe_add]
  exact arthurWeight_add_const volume (W.orthogonalProjectionOnto v.val) _

theorem fullWeight_integral (hp : S ≠ Set.univ) {k : rationalPoints C.G}
    (hk : k ∈ C.B.integralPoints) : U.fullWeight k = 0 := by
  obtain ⟨v, hv, _⟩ := C.invariantCut.exists_relative_center (Set.Subset.refl S) hp e
  have hw : relativeFlat e ρ S Set.univ ≠ ⊥ := by
    rw [relativeFlat_eq_map]
    intro h
    have hx : v.val.val ∈ (⊥ : Submodule ℝ V) := h ▸ Submodule.mem_map.mpr ⟨v.val, v.property, rfl⟩
    exact hv (Subtype.ext (Subtype.ext (show v.val.val = 0 from hx)))
  rw [← one_mul k, U.fullWeight_mul_integral _ _ hk]
  simp only [fullWeight, LocalParabolic.height_one, neg_zero, map_zero, Submodule.coe_zero,
    ← projectedWeight_eq_paired, projectedWeight_const hw]

variable (h : C.Integral) (b : RegularParameter π ρ S) (a : Fin (C.parabolics.n + 1))
local notation "λ₀" => C.modelVector h (C.chartVector a)
local notation "X" => U.family.data b
local notation "x" c:arg => U.facePoint h (C.chartVector a) (Eq.ge (C.chart_zeros a)) b c

/-- A common discriminant ratio and a common full weight on the
nonintegral part of one chamber radical, tested on integral conjugates. -/
def RadicalShell (r d : ℝ) : Prop := ∀ c : LeviClasses (U.y b),
  lieDiscriminantFactor F (x c) / lieDiscriminantFactor F ((X).point c) = r ∧
    ∀ (m : rationalPoints C.M) (n : rationalPoints C.G),
      n ∈ C.radical (C.chartVector a) → n ∉ C.B.integralPoints →
      (rationalAdjoint C.G).smul (rationalPoints.map C.i m * n)⁻¹ ((X).point c) ∈ lattice C.B →
      U.fullWeight n = d

theorem shellWeight_of_radicalShell {r d : ℝ} (hp : S ≠ Set.univ)
    (hs : U.RadicalShell h b a r d) (c : LeviClasses (U.y b)) :
    ToralCell.ShellWeight C.B (λ₀) (x c) U.fullWeight d := by
  intro l t k g hg
  have hm : rationalPoints.map (C.B.cellLeviHom (λ₀)) l ∈ (rationalPoints.map C.i).range := by
    change _ ∈ (SubgroupFunctor.range C.i).rationalPoints
    rw [((C.centralizer_iff _).mpr (C.chart_zeros a)).2]
    change _ ∈ C.faceGroup (C.chartVector a)
    rw [← C.faceGroup_range _ h]
    exact ⟨l, rfl⟩
  obtain ⟨m, hm⟩ := hm
  dsimp only [g] at hg ⊢
  rw [← hm, U.fullWeight_levi_mul, U.fullWeight_mul_integral _ _ k.property]
  split_ifs with ht
  · exact U.fullWeight_integral hp ht
  have hn : (t : rationalPoints C.G) ∈ C.radical (C.chartVector a) := by
    unfold LocalLevi.radical
    rw [← C.generic_modelVector h]
    exact t.property
  apply (hs c).2 m _ hn ht
  rw [← hm, ← mul_assoc, mul_inv_rev, mul_smul,
    smul_mem_lattice C.B (C.B.integralPoints.inv_mem k.property), U.facePoint_image] at hg
  exact hg

local notation "R" => relativeRoots e ρ Set.univ

theorem class_integral_of_radicalShell {r d : ℝ} (hp : S ≠ Set.univ)
    (hr : 1 ≤ r) (hd : 0 ≤ d) (hs : U.RadicalShell h b a r d)
    (χ : LeviClasses (U.y b) → ℂ) (c : LeviClasses (U.y b)) :
    (∫ t, (HeightBlock.hull R ((U.localBlock b χ).H c t) : ℂ) *
      (U.localBlock b χ).f c t ∂(U.localBlock b χ).ν c) =
      ((d * (1 - r⁻¹) : ℝ) : ℂ) * ∫ t, (U.localBlock b χ).f c t ∂(U.localBlock b χ).ν c := by
  let w : LeftQuotient (stabilizer (rationalPoints C.G) (show Space C.G from (X).point c)) → ℝ :=
    fun q => arthurWeight (X).μ ((X).Y c q)
  have hw : Measurable w := by
    refine (locallyConstant_of_open_right w (K := C.B.integralPoints)
      C.B.isOpen_integralPoints_localField ?_).continuous.measurable
    intro g k hk
    exact (U.weight b c (g * k)).trans ((U.fullWeight_mul_integral g k hk).trans
      (U.weight b c g).symm)
  obtain ⟨A⟩ := (U.exists_faceMeasures h (C.chartVector a) (C.chart_zeros a).ge b).choose_spec c
  have hsh : ToralCell.ShellWeight C.B (λ₀) (x c) (fun g => w (Quotient.mk _ g)) d := by
    intro l t k g hg
    exact (U.weight b c g).trans (U.shellWeight_of_radicalShell h b a hp hs c l t k hg)
  have hI := RationalLie.CellRow.Comparison.shell_measureAt
    (B := U.faceRow h (C.chartVector a) (C.chart_zeros a).ge b) (c := c)
    (m := U.faceMeasures h (C.chartVector a) (C.chart_zeros a).ge b) (z := (X).point c)
    (U.facePoint_image h (C.chartVector a) (C.chart_zeros a).ge b c)
    ((U.measures b).ν c) A (U.facePoint_cell h (C.chartVector a) (C.chart_zeros a).ge b c)
    w hw (fun _ => measureReal_nonneg) hd hr (hs c).1 hsh
    (χ c) (lieDiscriminantFactor F ((X).point c) : ℂ)
  refine Eq.trans ?_ hI
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hw' : HeightBlock.hull R ((U.localBlock b χ).H c t) = w t :=
    (U.hull_eq_weight (C.chamberEquiv e) b c t.out).trans (congrArg w (Quotient.out_eq t))
  exact congrArg (fun y : ℝ => (y : ℂ) * (U.localBlock b χ).f c t) hw'

/-- Only the nonintegral points of one radical need to be evaluated.
The full value then follows from the mass, with all class coefficients unchanged. -/
theorem value_of_radicalShell {r d : ℝ} (hp : S ≠ Set.univ) (hr : 1 ≤ r) (hd : 0 ≤ d)
    (hs : U.RadicalShell h b a r d) (χ : LeviClasses (U.y b) → ℂ) :
    U.family.value b χ = ((d * (1 - r⁻¹) : ℝ) : ℂ) * (U.localBlock b χ).mass := by
  rw [← U.localBlock_value, HeightBlock.value, HeightBlock.mass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => U.class_integral_of_radicalShell h b a hp hr hd hs χ c

end LocalLieFamily
end Langlands.Endoscopy.Weighted
