import Langlands.Global.AdelicNestedLeviSquareIntegrableInduction
import Langlands.Global.AdelicSquareIntegrableInducedSubmodule
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof

/-! # Finite families of intrinsic inducing forms in a nested Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "M" => fam.M Q
local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "X" => (fam.relativeSimpleRoots Q → ℝ)
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "inc" => map F M G j
local notation "KM" => K.comap (inc).toMonoidHom
local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance : LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

include hIQ in
set_option maxHeartbeats 1800000 in
/-- The two half moduli cancel the outer split translate of an inducing form.
The normalized intrinsic inducing profile is independent of the outer relative coordinate. -/
theorem normalizedRelativeLeviSlice_eq_of_splitEquivariant {f : A → ℂ}
    (hf : IsSplitComponentEquivariant (fam.p I) (fam.l I) f) (k : K) (x : X) :
    fam.normalizedRelativeLeviSlice x k f = fam.normalizedRelativeLeviSlice (0 : X) k f := by
  have hEval (x : X) (m : B) : fam.normalizedRelativeLeviSlice x k f m =
      (fam.halfModulus Q (map F M (fam.P Q) (fam.l Q) m))⁻¹ * f (inc m * k.val) := by
    let b := fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)
    let a : fam.positiveSplitComponent Q := ⟨b, fam.relativeParabolicSplitPoint_mem Q _⟩
    let c := fam.splitLift hIQ a
    have hc : map F (fam.P I) G (fam.p I) c.val = fam.relativeSplitAdelicPoint Q x :=
      (fam.map_splitLift hIQ a).trans (fam.map_relativeParabolicSplitPoint Q _)
    have hMod : fam.halfModulus I c.val = fam.halfModulus Q b :=
      standardNestedHalfModulusCompatibility F G fam I Q hIQ a c (fam.map_splitLift hIQ a)
    let mP := map F M (fam.P Q) (fam.l Q) m
    change (fam.halfModulus Q (b * mP))⁻¹ * f (fam.relativeSplitAdelicPoint Q x * inc m * k.val) = _
    rw [← hc, mul_assoc, fam.splitComponentEquivariant_apply I hf c.property, hMod]
    have hMul : fam.halfModulus Q (b * mP) = fam.halfModulus Q b * fam.halfModulus Q mP :=
      InducedInnerProductIntegrable.parameterPower_mul _ _ _
    have hb : fam.halfModulus Q b ≠ 0 := parameterPower_ne_zero _ b
    rw [hMul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hb]
  funext m
  exact (hEval x m).trans (hEval 0 m).symm

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "rhoM" => rho.restrict j
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM
/-- The moving compact translate in a normalized Levi slice is a continuous bounded
linear combination of finitely many fixed square-integrable intrinsic inducing forms. -/
def NestedLeviInducingProfilesStatement : Prop :=
  ∀ (hMax : IsMaximalCompactSubgroup F G K),
  ∀ (hMaxM : IsMaximalCompactSubgroup F M KM), IsIwasawaCompact ((low).p (low).bot) KM →
    IsClosedSubgroup rho →
  ∀ (f : A → ℂ), IsSquareIntegrableInducedForm K hMax.1 rho hsmooth hcalc (fam.p I) (fam.iU I) (fam.l I) f →
      ∃ (r : ℕ) (v : Fin r → B → ℂ) (c : Fin r → K → ℂ) (D : ℝ),
        0 ≤ D ∧
        (∀ a : Fin r, IsSquareIntegrableInducedForm KM hMaxM.1 rhoM hsM hcM
          ((low).p L) ((low).iU L) ((low).l L) (v a)) ∧
        (∀ a : Fin r, Continuous (c a)) ∧ (∀ (a : Fin r) (k : K), ‖c a k‖ ≤ D) ∧
        ∀ (x : X) (k : K) (m : B), fam.normalizedRelativeLeviSlice x k f m =
          ∑ a : Fin r, c a k * v a m

set_option maxHeartbeats 4100000 in
theorem nestedLeviInducingProfiles : fam.NestedLeviInducingProfilesStatement hIQ rho hsmooth hcalc (K := K) := by
  classical
  intro hMax hMaxM hKM hrho f hf
  let : CompactSpace K := isCompact_iff_compactSpace.mp hMax.1
  let g (k : K) := fam.normalizedRelativeLeviSlice (0 : X) k f
  let W : Submodule ℂ (A → ℂ) := Submodule.span ℂ (Set.range fun k : K => fun z : A => f (z * k.val))
  let : FiniteDimensional ℂ W := finiteDimensional_span_compactTranslates hMax hf.1.2.1 hf.1.2.2.1
  let V := Submodule.span ℂ (Set.range g)
  let a := (fam.relativeSplitCoordinatesEquiv Q).symm (0 : X)
  let w (m : B) := (fam.halfModulus Q (fam.relativeParabolicSplitPoint Q a *
    map F M (fam.P Q) (fam.l Q) m))⁻¹
  let T := (LinearMap.mulLeft ℂ w).comp (LinearMap.funLeft ℂ ℂ (fun m => fam.relativeSplitAdelicPoint Q 0 * inc m))
  let : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (S₂ := W.map T) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨fun z => f (z * k.val), Submodule.subset_span ⟨k, rfl⟩, rfl⟩)
  let S := squareIntegrableInducedForms ((low).p L) ((low).l L) hMaxM.1 rhoM hsM hcM ((low).iU L)
  have hV : V ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    exact fam.nestedLeviSquareIntegrableInduction hIQ hMax.1 rho hsmooth hcalc hMax hMaxM hKM hrho f hf 0 k)
  let z (k : K) : V := ⟨g k, Submodule.subset_span ⟨k, rfl⟩⟩
  let b := Module.finBasis ℂ V
  let c (i : Fin (Module.finrank ℂ V)) (k : K) := b.equivFun (z k) i
  have hz : Continuous z := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro m
    unfold g normalizedRelativeLeviSlice
    exact continuous_const.mul (hf.1.2.1.1.comp (continuous_const.mul continuous_subtype_val))
  have hc (i : Fin (Module.finrank ℂ V)) : Continuous (c i) :=
    (continuous_apply i).comp ((continuous_equivFun_basis b).comp hz)
  choose D hD using fun i => isCompact_univ.exists_bound_of_continuousOn (hc i).continuousOn
  let D₀ := ∑ i, max 0 (D i)
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨_, fun i => (b i).val, c, D₀, hD₀, fun i => hV (b i).property, hc, ?_, ?_⟩
  · intro i k
    exact (hD i k (Set.mem_univ _)).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun k _ => le_max_left 0 (D k)) (Finset.mem_univ i)))
  · intro x k m
    rw [fam.normalizedRelativeLeviSlice_eq_of_splitEquivariant hIQ hf.2.1 k x]
    have he := congrArg (fun u : V => u.val m) (b.sum_repr (z k)).symm
    simpa only [c, Module.Basis.equivFun_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z, g] using he

end Langlands.Global.StandardParabolicFamily
