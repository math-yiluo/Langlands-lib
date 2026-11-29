import Langlands.Global.AdelicWeightedNormalizedWeakLeviSlice
import Langlands.Global.AdelicNormOneAutomorphicExtension
import Langlands.Global.AdelicNormalizedLeviSliceAutomorphy

/-! # Finitely many logarithmically square-integrable tests for a weak Levi slice -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set Module
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions PositiveRealTorus
  InducedInnerProductIntegrable

private theorem exists_compact_slice_reconstruction {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → Y → ℂ) (hf : ∀ y, Continuous (fun x => f x y))
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f))) :
    ∃ (n : ℕ) (points : Fin n → X) (c : Fin n → X → ℂ) (B : ℝ),
      0 ≤ B ∧ (∀ j, Continuous (c j)) ∧ (∀ j x, ‖c j x‖ ≤ B) ∧
      ∀ x y, f x y = ∑ j, c j x * f (points j) y := by
  classical
  let V := Submodule.span ℂ (Set.range f)
  let : FiniteDimensional ℂ V := hfin
  obtain ⟨v, hv, hspan, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range f)
  choose points hp using hv
  let w (j : Fin (Module.finrank ℂ V)) : V := ⟨v j, Submodule.subset_span ⟨points j, hp j⟩⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp V.subtype hind
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    intro x _
    have hx : x.val ∈ (Submodule.span ℂ (Set.range w)).map V.subtype := by
      rw [Submodule.map_span, ← Set.range_comp, show V.subtype ∘ w = v from rfl, hspan]
      exact x.property
    obtain ⟨y, hy, he⟩ := hx
    exact (Subtype.ext (show y.val = x.val from he)) ▸ hy
  let b := Basis.mk hw ht
  let u (x : X) : V := ⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩
  obtain ⟨nodes, e, he⟩ := EisensteinJet.exists_evaluationEquiv V.subtype (Submodule.injective_subtype V)
  let c (j : Fin (Module.finrank ℂ V)) (x : X) : ℂ := b.equivFun (u x) j
  have hcont (j : Fin (Module.finrank ℂ V)) : Continuous (c j) := by
    let l := (LinearMap.proj j).comp (b.equivFun.toLinearMap.comp e.symm.toLinearMap)
    have heq : c j = fun x => l (fun q => f x (nodes q)) := by
      funext x
      change b.equivFun (u x) j = b.equivFun (e.symm (fun q => f x (nodes q))) j
      have hx : e (u x) = fun q => f x (nodes q) := funext (he (u x))
      rw [← hx, LinearEquiv.symm_apply_apply]
    rw [heq]
    exact l.continuous_of_finiteDimensional.comp (continuous_pi fun j => hf (nodes j))
  choose D hD using fun j => isCompact_univ.exists_bound_of_continuousOn (hcont j).continuousOn
  let B := ∑ j, max 0 (D j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨_, points, c, B, hB, hcont, fun j x => ?_, fun x y => ?_⟩
  · exact (hD j x (mem_univ _)).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun k _ => le_max_left 0 (D k)) (Finset.mem_univ j)))
  · have heq := congrArg (fun g : V => g.val y) (b.sum_repr (u x)).symm
    have hb (j : Fin (Module.finrank ℂ V)) : (b j).val = f (points j) := by
      rw [show b = Basis.mk hw ht from rfl, Basis.mk_apply]
      exact (hp j).symm
    simpa only [c, Basis.equivFun_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, u] using heq

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  (Q : StandardIndex F G fam.i fam.ν) {K : Subgroup (AdelicGroupPoints F G)}
  {d N : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "M" => fam.M Q
local notation "T" => fam.A Q
local notation "i" => fam.a Q
local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "X" => (fam.relativeSimpleRoots Q → ℝ)
local notation "Z" => intrinsicSubgroup F T
local notation "pt" => positivePointMap F M T i
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "inc" => map F M G j
local notation "rhoM" => rho.restrict j
local notation "low" => fam.intrinsicStandardFamily Q
local notation "KM" => K.comap (inc).toMonoidHom
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom

local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance : LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

set_option maxHeartbeats 1200000 in
/-- Relative translation in the normalized Levi slice can be taken at its positive
central point on the intrinsic Levi. -/
theorem normalizedRelativeLeviSlice_eq_slice_zero (x : X) (k : K) (f : A → ℂ) (m : B) :
    fam.normalizedRelativeLeviSlice x k f m = fam.normalizedRelativeLeviSlice (0 : X) k f
      (pt ((fam.relativeSplitCoordinatesEquiv Q).symm x).val * m) := by
  let b := (fam.relativeSplitCoordinatesEquiv Q).symm x
  have hb : (fam.relativeSplitCoordinatesEquiv Q).symm (0 : X) = 1 := by
    let e := (fam.relativeCorootHaar Q).choose
    apply (fam.relativeSplitCoordinatesEquiv Q).injective
    rw [(fam.relativeSplitCoordinatesEquiv Q).apply_symm_apply]
    change 0 = (e 1).toAdd
    rw [map_one]
    rfl
  unfold normalizedRelativeLeviSlice
  rw [fam.relativeSplitAdelicPoint_zero Q, hb]
  have h0 : fam.relativeParabolicSplitPoint Q 1 = 1 := by simp [relativeParabolicSplitPoint]
  rw [h0, one_mul, one_mul, map_mul, map_mul]
  rfl

variable {r : ℕ} (e : (fam.A Q).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)))

local notation "logA" => positiveLogCoordinateEquiv F T (ULift (Fin r)) e

/-- A normalized weak Levi slice on norm-one points is reconstructed from finitely many
actual lower-rank logarithmically square-integrable tests. Their coefficients are
continuous in the positive point and compact variable and grow at most polynomially
in the positive logarithm. -/
def WeakLeviInductionTestsStatement : Prop :=
  WeakConstantTermLeviTemperedStatement → 0 < N → IsClosedSubgroup rho →
  IsIwasawaCompact (fam.p fam.bot) K →
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F M KM →
  IsIwasawaCompact ((low).p (low).bot) KM →
  ∀ (Φ ψ : A → ℂ), IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ ψ →
    ∃ (s : ℕ) (n : Fin s → ℕ) (test : ∀ a : Fin s, Fin (n a) → B → ℂ)
      (w : ∀ a : Fin s, Fin (n a) → Z → K → ℂ) (C : ℝ) (D : ℕ),
      0 ≤ C ∧ (∀ a b, IsLogSquareIntegrableAutomorphicForm F M KM rhoM hsM hcM (test a b)) ∧
      (∀ a b, Continuous (fun z : Z × K => w a b z.1 z.2)) ∧
      (∀ a b z k, ‖w a b z k‖ ≤ C * (1 + ‖(logA z).toAdd‖) ^ D) ∧
      ∀ z k (m : normOneSubgroup F M),
        fam.normalizedRelativeLeviSlice (0 : X) k ψ (pt z * m.val) =
          ∑ a, ∑ b, w a b z k * test a b m.val

set_option maxHeartbeats 4000000 in
theorem weakLeviInductionTests : fam.WeakLeviInductionTestsStatement Q rho hsmooth hcalc e (K := K) := by
  classical
  intro hWeak hN hrho hK hMax hMaxM hKM Φ ψ hΦ hψ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hMax.1
  let hM := (fam.isCompatible Q).levi.isConnectedReductive
  let hT := (fam.isCompatible Q).splitComponent
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM hT
  let : (characterRestrict i).range.FiniteIndex := hT.finiteIndex_range_characterRestrict hM
  have hrhoM : IsClosedSubgroup rhoM :=
    ((fam.isCompatible Q).levi.isClosedSubgroup.comp (fam.isCompatible Q).parabolic.isClosedSubgroup).comp hrho
  obtain ⟨s, nodes, u, C₀, D, hC₀, hu, hU, hInterp⟩ := fam.weakLeviSliceInterpolation Q rho hsmooth e hψ
  let g (a : Fin s) (k : K) (m : B) := fam.normalizedRelativeLeviSlice (0 : X) k ψ (pt (nodes a) * m)
  have hGcont (a : Fin s) (m : B) : Continuous (fun k => g a k m) := by
    unfold g normalizedRelativeLeviSlice
    exact continuous_const.mul (hψ.isAutomorphicOn.2.1.1.comp (continuous_const.mul continuous_subtype_val))
  have hGfin (a : Fin s) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (g a))) := by
    let V : Submodule ℂ (A → ℂ) := Submodule.span ℂ (Set.range fun k : K => fun x => ψ (x * k.val))
    let : FiniteDimensional ℂ V := finiteDimensional_span_compactTranslates hMax
      hψ.isAutomorphicOn.2.1 hψ.isAutomorphicOn.2.2.1
    let m₀ (m : B) := pt (nodes a) * m
    let w (m : B) := (fam.halfModulus Q (fam.relativeParabolicSplitPoint Q
      ((fam.relativeSplitCoordinatesEquiv Q).symm (0 : X)) * map F M (fam.P Q) (fam.l Q) (m₀ m)))⁻¹
    let eval := LinearMap.funLeft ℂ ℂ (fun m => fam.relativeSplitAdelicPoint Q 0 * inc (m₀ m))
    let L := (LinearMap.mulLeft ℂ w).comp eval
    apply Submodule.finiteDimensional_of_le (S₂ := V.map L)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨fun x => ψ (x * k.val), Submodule.subset_span ⟨k, rfl⟩, rfl⟩
  choose n points c C hC hc hBound hRec using fun a =>
    exists_compact_slice_reconstruction (g a) (hGcont a) (hGfin a)
  let π := normOneProjection F M T i hi _ e hT.1.2
  let test (a : Fin s) (b : Fin (n a)) (m : B) := g a (points a b) (π m).val
  let w (a : Fin s) (b : Fin (n a)) (z : Z) (k : K) := u a z * c a b k
  let C₁ := ∑ a, C a
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg (fun a _ => hC a)
  refine ⟨s, n, test, w, C₀ * C₁, D, mul_nonneg hC₀ hC₁, ?_, ?_, ?_, ?_⟩
  · intro a b
    let k := points a b
    have hAut := fam.normalizedLeviSliceAutomorphy Q hsmooth rho hKM hMaxM hrho ψ hψ.isAutomorphicOn 0 k
    have hTrans := IsAutomorphicFunctionOn.leftTranslate hcM hAut (pt (nodes a))
    have hConj : (MulAut.conj (pt (nodes a))⁻¹).toMonoidHom = MonoidHom.id B := by
      apply MonoidHom.ext
      intro x
      change (pt (nodes a))⁻¹ * x * ((pt (nodes a))⁻¹)⁻¹ = x
      rw [(positivePointMap_commute F M T i hT.1.2 (nodes a) x).inv_left.eq,
        mul_assoc, mul_inv_cancel, mul_one]
    rw [hConj, Subgroup.map_id] at hTrans
    exact normOneLogSquareIntegrableExtension T i hi e hT.1.2 rhoM hsM hcM KM hM hT hN hrhoM hMaxM.1
      (g a k) hTrans
      (fam.memLp_normalizedRelativeWeakLeviSlice_centralPoint Q rho hsmooth hcalc hK hWeak hMax hrho
        hΦ hψ 0 k (nodes a))
  · exact fun a b => ((hu a).comp continuous_fst).mul ((hc a b).comp continuous_snd)
  · intro a b z k
    have hCa : C a ≤ C₁ := Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a)
    rw [show w a b z k = u a z * c a b k from rfl, norm_mul]
    calc
      _ ≤ (C₀ * (1 + ‖(logA z).toAdd‖) ^ D) * C₁ :=
        mul_le_mul (hU a z) ((hBound a b k).trans hCa) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · intro z k m
    rw [hInterp 0 k z m.val]
    refine Finset.sum_congr rfl fun a _ => ?_
    change u a z * g a k m.val = _
    rw [hRec a k m.val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [w, test, π, normOneProjection_normOne, mul_assoc]

end Langlands.Global.StandardParabolicFamily
