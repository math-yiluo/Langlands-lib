import Langlands.Global.AdelicWeakLeviInductionTests
import Langlands.Global.AdelicNormalizedWeakLeviSliceTop
import Langlands.Global.AdelicNormOneWeakLinearCombination
import Langlands.Global.AdelicIntrinsicWeakConstantTerm
import Langlands.Global.AdelicWeakConstantTermAssembly
import Langlands.Global.AdelicConstantTermAutomorphyProof

/-! # Lower weak terms of the finite logarithmically square-integrable tests -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  (Q : StandardIndex F G fam.i fam.ν) {K : Subgroup (AdelicGroupPoints F G)} {d N : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "M" => fam.M Q
local notation "T" => fam.A Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "X" => (fam.relativeSimpleRoots Q → ℝ)
local notation "Z" => intrinsicSubgroup F T
local notation "low" => fam.intrinsicStandardFamily Q
local notation "KM" => K.comap (map F M G j).toMonoidHom
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "KinfM" => (KM).comap (ofInfinite F M).toMonoidHom
local notation "rhoM" => rho.restrict j
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "z[" x "]" => ((fam.relativeSplitCoordinatesEquiv Q).symm x).val

local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance : LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

variable {r : ℕ} (e : (fam.A Q).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)))

local notation "logA" => positiveLogCoordinateEquiv F T (ULift (Fin r)) e

/-- The same finite lower tests and coefficients that reconstruct a normalized weak Levi
slice also reconstruct its nested weak terms on the intrinsic norm-one group. -/
def WeakLeviInductionTermsStatement : Prop :=
  AdelicAutomorphicExponentDecompositionStatement → WeakConstantTermLeviTemperedStatement →
  0 < N → IsClosedSubgroup rho → IsIwasawaCompact (fam.p fam.bot) K →
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F M KM →
  IsIwasawaCompact ((low).p (low).bot) KM →
  ∀ (Φ ψ : A → ℂ), IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ ψ →
    ∃ (s : ℕ) (n : Fin s → ℕ) (test : ∀ a : Fin s, Fin (n a) → B → ℂ)
      (w : ∀ a : Fin s, Fin (n a) → Z → K → ℂ) (C : ℝ) (D : ℕ),
      0 ≤ C ∧ (∀ a b, IsLogSquareIntegrableAutomorphicForm F M KM rhoM hsM hcM (test a b)) ∧
      (∀ a b, Continuous (fun z : Z × K => w a b z.1 z.2)) ∧
      (∀ a b z k, ‖w a b z k‖ ≤ C * (1 + ‖(logA z).toAdd‖) ^ D) ∧
      (∀ (x : X) (k : K) (m : normOneSubgroup F M),
        fam.normalizedRelativeLeviSlice x k ψ m.val = ∑ a, ∑ b, w a b z[x] k * test a b m.val) ∧
      ∀ (I : StandardIndex F G fam.i fam.ν) (hIQ : I ≤ Q) (χ : A → ℂ),
        fam.IsWeakConstantTerm hsmooth Kinf rho I Φ χ →
        ∃ (weak : ∀ a : Fin s, Fin (n a) → B → ℂ),
          (∀ a b, (low).IsWeakConstantTerm hsM KinfM rhoM (fam.intrinsicStandardIndex Q I hIQ)
            (test a b) (weak a b)) ∧
          ∀ (x : X) (k : K) (m : normOneSubgroup F M),
            fam.normalizedRelativeLeviSlice x k χ m.val = ∑ a, ∑ b, w a b z[x] k * weak a b m.val

set_option maxHeartbeats 5400000 in
theorem weakLeviInductionTerms : fam.WeakLeviInductionTermsStatement Q rho hsmooth hcalc e (K := K) := by
  classical
  intro hDec hWeak hN hrho hK hMax hMaxM hKM Φ ψ hΦ hψ
  obtain ⟨s, n, test, w, C, D, hC, hTest, hCont, hBound, hEval⟩ :=
    fam.weakLeviInductionTests Q rho hsmooth hcalc e hWeak hN hrho hK hMax hMaxM hKM Φ ψ hΦ hψ
  have hEval' (x : X) (k : K) (m : normOneSubgroup F M) :
      fam.normalizedRelativeLeviSlice x k ψ m.val = ∑ a, ∑ b, w a b z[x] k * test a b m.val := by
    rw [fam.normalizedRelativeLeviSlice_eq_slice_zero Q]
    exact hEval z[x] k m
  refine ⟨s, n, test, w, C, D, hC, hTest, hCont, hBound, hEval', ?_⟩
  intro I hIQ χ hχ
  let L := fam.intrinsicStandardIndex Q I hIQ
  let hM := (fam.isCompatible Q).levi.isConnectedReductive
  have hrhoM : IsClosedSubgroup rhoM :=
    ((fam.isCompatible Q).levi.isClosedSubgroup.comp (fam.isCompatible Q).parabolic.isClosedSubgroup).comp hrho
  have hTestTop (a : Fin s) (b : Fin (n a)) :
      (low).IsWeakConstantTerm hsM KinfM rhoM (low).top (test a b) (test a b) :=
    (low).isWeakConstantTerm_top (hTest a b)
  have hExists {f : B → ℂ} (hf : (low).IsAutomorphicOn hsM KinfM rhoM (low).top f) :
      ∃ v, (low).IsWeakConstantTerm hsM KinfM rhoM L f v := by
    have hCT := constantTermAutomorphy F M low KinfM rhoM hsM hrhoM (low).top L ((low).le_top L) f hf
    obtain ⟨labels, terms, h⟩ := hDec F M hM KM rhoM hsM hMaxM hrhoM low hKM L ((low).constantTerm L f) hCT
    exact ⟨(low).unitaryExponentSum L labels terms, labels, terms, h, rfl⟩
  choose weak hWeakTest using fun a b => hExists (hTestTop a b).isAutomorphicOn
  have hCTAut : AdelicStandardConstantTermAutomorphyStatement := by
    intro F _ _ G _ _ _ _ K _ _ rho hsmooth _ hrho fam _ Q P hQP f hf
    exact constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth hrho P Q hQP f hf
  have hNested := isWeakConstantTerm_of_nested_automorphy hCTAut hDec hMax hrho fam hK hIQ hΦ hψ hχ
  refine ⟨weak, hWeakTest, fun x k m => ?_⟩
  let f := fam.normalizedRelativeLeviSlice x k ψ
  have hTop : (low).IsWeakConstantTerm hsM KinfM rhoM (low).top f f := by
    simpa only [one_mul, f] using fam.normalizedWeakLeviSliceTop Q rho hsmooth hKM hMaxM hrho hψ x k
      (1 : B) (fun g => Commute.one_left g)
  obtain ⟨v, hv⟩ := hExists hTop.isAutomorphicOn
  have he := fam.intrinsicWeakConstantTerm hIQ hsmooth Kinf rho hsM KinfM rhoM K
    hψ.isAutomorphicOn hNested x k hv
  rw [← he]
  let Index := Σ a : Fin s, Fin (n a)
  let c (i : Index) := w i.1 i.2 z[x] k
  have h := (low).normOneWeakLinearCombination L hsM KinfM rhoM (Index := Index) c hTop
    (fun i => hTestTop i.1 i.2) hv (fun i => hWeakTest i.1 i.2)
    (fun z => by
      change f z.val = ∑ i : Σ a : Fin s, Fin (n a), w i.1 i.2 z[x] k * test i.1 i.2 z.val
      rw [Fintype.sum_sigma]
      exact hEval' x k z) m
  change v m.val = (∑ i : Σ a : Fin s, Fin (n a), w i.1 i.2 z[x] k * weak i.1 i.2 m.val) at h
  rwa [Fintype.sum_sigma] at h

end Langlands.Global.StandardParabolicFamily
