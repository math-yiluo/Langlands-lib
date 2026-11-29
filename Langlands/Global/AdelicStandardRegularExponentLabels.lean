import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicEisensteinConstantTermProof
import Langlands.Global.AdelicIntertwiningElementaryChainStatement
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction
import Langlands.Global.AdelicStandardBruhatRepresentatives
import Langlands.Global.CuspidalTestExpansion.PieceLabelBound

/-! # Regular Eisenstein constant-term exponents in a standard family -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Points" => AdelicGroupPoints F G
local notation "Param[" j "]" => ComplexCharacterParameter F (fam.P j)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The real part of the normalized inducing label is a nonpositive combination of
source Levi simple roots, restricted to the smaller source split component. -/
def HasInducingExponentRootBound (I Q : Idx) (ν : Param[Q]) : Prop :=
  ∃ (m : ℕ) (α : Fin m → characterLattice fam.T) (c : Fin m → ℝ),
    (∀ j, α j ∈ I.val) ∧ (∀ j, c j ≤ 0) ∧
    parameterRealPart F (fam.A Q).toGrp
      (parameterRestrict (fam.a Q ≫ fam.l Q) (ν - halfModulusParameter F (fam.P Q))) =
        ∑ j, c j ⊗ₜ[ℤ] (fam.f Q ≫ α j)

variable [Fintype (relativeWeylGroup fam.i)]
  [∀ Q : StandardIndex F G fam.i fam.ν, Mono (CommGroupScheme.groupHom (fam.f Q)).hom.hom.left]

/-- An affine family of labels for one target, valid throughout a regular chamber and
bounded by the half modulus at imaginary parameters. -/
def HasRegularConstantTermExponentLabels (I J : Idx) {K : Subgroup Points}
    (hK : IsIwasawaCompact (fam.p I) K) (φ : Points → ℂ) (n : ℕ)
    (R : ℝ) (k : ℕ) (L : Fin k → Param[I] →ₗ[ℂ] Param[J]) (c : Fin k → Param[J]) : Prop :=
  (∀ j (x : RealCharacterParameter F (fam.P I))
      (s : PositiveRealTorus.intrinsicSubgroup F (fam.A J)), fam.IsDominantSplitPoint J s →
    let a := PositiveRealTorus.positivePointMap F (fam.P J) (fam.A J) (fam.a J ≫ fam.l J) s
    ‖parameterPower F (fam.P J) (L j (imaginaryParameter F (fam.P I) x) + c j) a‖ ≤
      ‖fam.halfModulus J a‖) ∧
  ∀ lam : Param[I], (fam.rootPresentation I).IsRegularParameter
      (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
      fam.maximalSplit.isSplitSubtorus.1 R lam →
    ∃ f : Fin k → Points → ℂ,
      (∀ j, fam.HasPolynomialOrbit J (L j lam + c j) n (f j)) ∧
      fam.constantTerm J (hK.eisensteinSeries φ lam) = ∑ j, f j

/-- With signed degree-bounded expansions of the inducing constant terms, one bound on
the number of regular affine labels works for all target indices of the standard family. -/
def StandardRegularExponentLabelsStatement : Prop :=
  ∀ (K : Subgroup Points) (h₀ : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
      ∀ (I : Idx) (φ : Points → ℂ) (n : ℕ),
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ →
        (∀ Q : Idx, Q ≤ I → ∃ (s : Finset Param[Q]) (u : Param[Q] → Points → ℂ),
          fam.constantTerm Q φ = ∑ ν ∈ s, u ν ∧
          ∀ ν ∈ s,
            fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q (u ν) ∧
            fam.HasPolynomialOrbit Q ν n (u ν) ∧ fam.HasInducingExponentRootBound I Q ν) →
        ∃ b : ℕ, ∀ J : Idx, ∃ (R : ℝ) (k : ℕ)
          (L : Fin k → Param[I] →ₗ[ℂ] Param[J]) (c : Fin k → Param[J]),
            k ≤ b ∧ fam.HasRegularConstantTermExponentLabels I J
              (fam.isIwasawaCompact_of_minimal h₀ I) φ n R k L c

set_option maxHeartbeats 5000000 in
theorem standardRegularExponentLabels : fam.StandardRegularExponentLabelsStatement := by
  classical
  intro K h₀ hMax N d rho hsmooth hrho I φ degree hφ hSigned
  let hK := fam.isIwasawaCompact_of_minimal h₀ I
  have hexists (J : Idx) : ∃ (R : ℝ) (k : ℕ)
      (L : Fin k → Param[I] →ₗ[ℂ] Param[J]) (c : Fin k → Param[J]),
      fam.HasRegularConstantTermExponentLabels I J hK φ degree R k L c := by
    obtain ⟨-, -, CM, cs, hcs⟩ := relativeWeylCoxeter F G fam.connectedReductive fam.T fam.i
      fam.maximalSplit fam.ν fam.generic
    let PI := fam.simpleRootsOfIndex I
    let PJ := fam.simpleRootsOfIndex J
    have hPI : rootSet fam.i fam.ν PI = I.val :=
      congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
    have hPJ : rootSet fam.i fam.ν PJ = J.val :=
      congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex J)
    obtain ⟨lift, hlift, -, hreps⟩ :=
      fam.exists_standardBruhatRepresentatives cs PI PJ I J 1 hcs hPI hPJ
    let Wm := {v : relativeWeylGroup fam.i // IsMinimal cs PJ PI v}
    let Iv : Wm → Idx := fun v => fam.indexOfSimpleRoots (intersectionSubset cs PJ PI v.val)
    let Jv : Wm → Idx := fun v => fam.indexOfSimpleRoots (intersectionSubset cs PI PJ v.val⁻¹)
    have hpieces (v : Wm) : Nonempty (StandardBruhatPiece fam I J (Iv v) (Jv v) (lift v)) := by
      have hv : (QuotientGroup.mk (lift v) : relativeWeylGroup fam.i) = v.val := hlift v
      have hmin : IsMinimal cs PJ PI (QuotientGroup.mk (lift v) : relativeWeylGroup fam.i) := by
        rw [hv]
        exact v.property
      have h := fam.standardBruhatPiece (lift v) cs PI PJ hcs hmin
      rw [fam.indexOfSimpleRoots_simpleRootsOfIndex I, fam.indexOfSimpleRoots_simpleRootsOfIndex J]
        at h
      simpa only [hv] using h
    let piece (v : Wm) := (hpieces v).some
    have hIv (v : Wm) : Iv v ≤ I := by
      have h := (fam.indexOfSimpleRoots_le _ _).mpr (intersectionSubset_subset cs PJ PI v.val)
      rwa [fam.indexOfSimpleRoots_simpleRootsOfIndex] at h
    have hJv (v : Wm) : Jv v ≤ J := by
      have h := (fam.indexOfSimpleRoots_le _ _).mpr (intersectionSubset_subset cs PI PJ v.val⁻¹)
      rwa [fam.indexOfSimpleRoots_simpleRootsOfIndex] at h
    have hpos (v : Wm) (α : characterLattice fam.T) (hα : α ∈ I.val) :
        schemeWeylCharacterAction fam.i (QuotientGroup.mk (lift v)) α ∈ positiveRelativeRoots fam.i fam.ν := by
      rw [show (QuotientGroup.mk (lift v) : relativeWeylGroup fam.i) = v.val from hlift v]
      have hα' : α ∈ rootSet fam.i fam.ν PI := hPI.symm ▸ hα
      obtain ⟨a, ha, rfl⟩ := hα'
      exact (hcs.2.2.1 _ a).mp (((minimalityLengthCriterion_proof cs PJ PI _).mp v.property).2 a ha)
    have hproj (v : Wm) : ∃ π : fam.P (Jv v) ⟶ fam.M (Jv v), fam.l (Jv v) ≫ π = 𝟙 _ := by
      obtain ⟨-, -, π, -, -, hπ, -⟩ :=
        (fam.isCompatible (Jv v)).levi.exists_unipotentRadical_retraction
      exact ⟨π, hπ⟩
    choose π hπ using hproj
    choose s u hsum hcomp using fun v : Wm => hSigned (Iv v) (hIv v)
    have hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K := by
      have hmin : fam.indexOfSimpleRoots ∅ = ⟨∅, Set.empty_subset _⟩ :=
        Subtype.ext (rootSet_empty fam.i fam.ν)
      rw [hmin]
      exact h₀
    let hK' (v : Wm) := ((piece v).iwasawa K hKmin).1
    have instP : ∀ v : Wm, IsClosedImmersion ((piece v).source.inclusion ≫ fam.p I).hom.hom.left :=
      fun v => instClosedSourcePiece fam (piece v)
    have instU : ∀ v : Wm, IsClosedImmersion
        (fam.iU (Iv v) ≫ (piece v).source.inclusion ≫ fam.p I).hom.hom.left :=
      fun v => instClosedSourceRadicalPiece fam (piece v)
    have instV : ∀ v : Wm, IsClosedImmersion
        (fam.iU (Jv v) ≫ (piece v).target.inclusion ≫ fam.p J).hom.hom.left :=
      fun v => instClosedTargetRadicalPiece fam (piece v)
    obtain ⟨R, hR⟩ := eisensteinConstantTerm F G (fam.P I) (fam.M I) (fam.U I) (fam.P J)
      (fam.U J) (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) (fam.rootPresentation I)
      (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
      (fam.p J) (fam.iU J) Wm (fun v => (lift v).val)
      (fun v => fam.P (Iv v)) (fun v => fam.U (Iv v)) (fun v => fam.P (Jv v)) (fun v => fam.U (Jv v))
      (fun v => (piece v).source.inclusion) (fun v => fam.iU (Iv v))
      (fun v => (piece v).target.inclusion) (fun v => fam.iU (Jv v))
      fam.connectedReductive (fam.isUnipotentRadical I) (fam.isCompatible J).parabolic
      (fam.isUnipotentRadical J) hreps
      (fun v => by rw [(piece v).source.inclusion_comp]; exact (fam.isCompatible (Iv v)).parabolic)
      (fun v => fam.isUnipotentRadical (Iv v))
      (fun v => by rw [(piece v).target.inclusion_comp]; exact (fam.isCompatible (Jv v)).parabolic)
      (fun v => fam.isUnipotentRadical (Jv v)) (fun v => (piece v).geometry) K hK hK' rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) φ hMax hrho hφ
    let Labels := Σ v : Wm, (s v : Type)
    let e := Fintype.equivFin Labels
    let L (j : Labels) := (piece j.1).exponentSlope (hJv j.1) (π j.1)
    let c (j : Labels) := (piece j.1).exponentOffset (hJv j.1) (π j.1) j.2.val
    refine ⟨R, Fintype.card Labels, L ∘ e.symm, c ∘ e.symm, ?_, ?_⟩
    · intro j x a ha
      let v := (e.symm j).1
      let ν := (e.symm j).2
      obtain ⟨m, α, coef, hα, hcoef, hμ⟩ := (hcomp v ν.val ν.property).2.2
      exact (piece v).pieceSeries_exponentBound (hJv v) (π v) (hπ v) (hpos v)
        ν.val α coef hα hcoef hμ x a ha
    · intro lam hlam
      have hexp (v : Wm) := (piece v).pieceSeries_exponentExpansion (hK' v) (hJv v) (π v)
      have hAux (v : Wm) : ∃ t : Param[Iv v] → Points → ℂ,
          (∀ ν ∈ s v, fam.HasPolynomialOrbit J
            ((piece v).exponentSlope (hJv v) (π v) lam + (piece v).exponentOffset (hJv v) (π v) ν)
            degree (t ν)) ∧
          (piece v).cosetSeries (hK' v) φ lam = ∑ ν ∈ s v, t ν := by
        have hCT := constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom)
          rho hsmooth hrho I (Iv v) (hIv v) φ hφ
        apply hexp v (hπ v) φ (s v) (u v) degree hCT.2.1.1 hCT.1 (hsum v) ?_ lam ?_
          (fun g => (hR lam hlam g).2.1 v)
        · intro ν hν
          obtain ⟨hu, horbit, -⟩ := hcomp v ν hν
          exact ⟨hu.2.1.1, fun x hx g => hu.1 x (Subgroup.mem_sup_left hx) g, horbit⟩
        · intro y
          let coset : RelativeRationalCosets F ((piece v).target.inclusion ≫ fam.p J) (fam.p J) :=
            Quotient.mk _ 1
          have hint := (hR lam hlam ((coset.out : Points)⁻¹ * y)).1 v coset
          rwa [mul_inv_cancel_left] at hint
      choose f hf heq using hAux
      let terms (j : Labels) := f j.1 j.2.val
      refine ⟨terms ∘ e.symm, fun j => hf (e.symm j).1 (e.symm j).2.val (e.symm j).2.property, ?_⟩
      have hCTeq : fam.constantTerm J (hK.eisensteinSeries φ lam) =
          ∑ v : Wm, (piece v).cosetSeries (hK' v) φ lam := by
        funext g
        rw [Finset.sum_apply]
        exact (hR lam hlam g).2.2
      calc
        _ = ∑ v : Wm, (piece v).cosetSeries (hK' v) φ lam := hCTeq
        _ = ∑ j : Labels, terms j := by
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun v _ => (heq v).trans (Finset.sum_coe_sort (s v) (f v)).symm
        _ = ∑ j, (terms ∘ e.symm) j := (Equiv.sum_comp e.symm terms).symm
  choose R k L c hdata using hexists
  let : Finite Idx := (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i
    fam.ν).finite_subsets.to_subtype
  let : Fintype Idx := Fintype.ofFinite _
  refine ⟨Finset.univ.sup k, fun J => ⟨R J, k J, L J, c J, ?_, hdata J⟩⟩
  exact Finset.le_sup (f := k) (Finset.mem_univ J)

end Langlands.Global.StandardParabolicFamily
