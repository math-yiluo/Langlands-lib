import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularExpansion
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineGram
import Langlands.Global.AdelicEisensteinFamilyImaginaryAutomorphyProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
open scoped Classical TensorProduct
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "X₁" => (Fin 1 → ℝ)
variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))

private local instance (fam : StandardParabolicFamily F G) (S : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := (fam.standardPresentation S).mono_groupHom_f
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
local notation "S₀" => familyIndex (Fam) J
open scoped Real

/-- A standard scattering expansion from the minimal parabolic specializes to
an automorphic function with unitary normalized constant terms. -/
theorem StandardExpansion.unitary (hJ : J.roots = ∅) (hk : IsMaximalCompactSubgroup F G K)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) {v : H → ℂ} {f : C_c(H, ℂ)} {B : Λ → H → ℂ}
    (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
    (x : RealCharacterParameter F P[J]) :
    let φ := B (imaginaryParameter F P[J] x)
    (Fam).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (Fam).top φ ∧
      UnitaryTerms (Fam) φ := by
  let fam := Fam
  let I := S₀
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  have hj : J.roots ⊆ simpleRelativeRoots i ν := I.property
  refine ⟨?_, ?_⟩
  · apply (fam.isAutomorphicOn_top_iff rho hs hc _ _).mpr
    exact standardEisensteinFamily_isAutomorphicFunctionOn hG hi hν D hj (hK J) rho hs hc hN hr hk
      A.vec A.b B A.DE (fun j => (A.hvec j).1) A.hb A.hE A.hser (A.him ⟨x, rfl⟩)
  let r := fam.rootPresentation I
  let hA := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hT := hi.isSplitSubtorus.1
  suffices ha : RegularExpansion fam I (hK J) r hA hT A.vec A.b B by
    exact (ha.unitary hk hr A.hvec x (fun j _ hj' => hj'.unitary hk hN hr (A.hvec j) x)).2.2
  refine ⟨hJ, A.hb, A.DE, A.him, A.hE, ?_⟩
  intro R n e
  have ht : restrictToTorus F i ν J.roots = fam.torusRestrictReal I := by
    have h : torusToParabolic F i ν J.roots = fam.torus I ≫ fam.l I := by
      let : Mono (fam.p I).hom.hom.left := (fam.isCompatible I).parabolic.isClosedSubgroup.mono
      have hpOver : Mono (fam.p I).hom.hom := Over.mono_of_mono_left _
      let : Mono (fam.p I) := (Grp.forget _).mono_of_mono_map (f := fam.p I) hpOver
      apply (cancel_mono (fam.p I)).mp
      exact (torusToParabolic_comp F i ν J.roots).trans (by
        rw [Category.assoc]
        exact (fam.torus_comp I).symm)
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [h]
  obtain ⟨R₁, hR₁⟩ := fam.exists_isRegularParameter_of_coroot_lt D I hA hT R
  obtain ⟨R₂, hR₂⟩ := A.hser
  let M := max R₁ R₂
  refine ⟨{s | IsStandardRegularParameter D J.roots M (e s)},
    isOpen_setOf_isStandardRegularParameter hi D M e, ?_, ?_⟩
  · obtain ⟨lam, hlam⟩ := exists_isStandardRegularParameter hG hi hν D hj M
    exact ⟨e.symm lam, by simpa only [mem_ofPred_eq, LinearEquiv.apply_symm_apply] using hlam⟩
  intro s hs'
  refine ⟨hR₁ _ ?_, hR₂ _ (fun a ha hn => (le_max_right R₁ R₂).trans_lt (hs' a ha hn))⟩
  intro a ha hn
  rw [← ht]
  exact (le_max_left R₁ R₂).trans_lt (hs' a ha hn)

/-- Exact Maass–Selberg diagonal beyond a threshold, away from the fixed
parameter. The coefficients are ordered by equal and opposite Weyl signs. -/
def ExactDiagonal (R₀ : ℝ) (P : ℝ → ℝ → ℝ → ℂ) (a b c d : ℝ → ℝ → ℂ) : Prop :=
  ∀ R : ℝ, R₀ < R → ∀ t : ℝ, t ≠ 0 →
    P R t t = 2 * R * a t t + (deriv (fun x => a x t) t - deriv (fun x => b x t) t) / Complex.I +
      π * pairedPole (fun x => c x x) (fun x => d x x) (R / π) t

variable (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (L : ∀ S : ArthurTruncation.StandardIndex hG hi ν, LeviChart hG hi S hK)
  (Z : CentreChart (F := F) (i := i))

include hν in
/-- The same threshold works for every pair of standard expansions, for all
real line parameters other than zero. -/
theorem exists_exactDiagonal (hJ : J.roots = ∅) (hk : IsMaximalCompactSubgroup F G K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (Y : V T)
    (hY : ∀ α ∈ simpleRelativeRoots i ν, 0 < RealTorusSpace.eval T α Y) :
    ∃ R₀ : ℝ, ∀ {v v' : H → ℂ} {f f' : C_c(H, ℂ)} {B B' : Λ → H → ℂ},
      StandardExpansion hG hi D J hK rho hs hc proj v f B →
      StandardExpansion hG hi D J hK rho hs hc proj v' f' B' →
      let x := corootPath (L J).e er
      let P₀ := truncatedGram hG hi D J hρ hK₀ (fun S => (L S).n) (fun S => (L S).e) Z.measure x Y B B'
      ∀ a b c d, CompactDiagonal P₀ a b c d → ExactDiagonal R₀ P₀ a b c d := by
  obtain ⟨R₀, hR₀⟩ := exists_imaginaryExpansion hG hi hν D hK₀ hρ hK rho hs Z.measure
    hk hpos hr Z.haar Y hY
  refine ⟨R₀, ?_⟩
  intro v v' f f' B B' A A' x P₀ a b c d h R hR t ht
  let y := (L J).e (x t)
  obtain ⟨ha, hu⟩ := StandardExpansion.unitary hG hi hν D J hK rho hs hc proj hJ hk hN hr A y
  obtain ⟨ha', hu'⟩ := StandardExpansion.unitary hG hi hν D J hK rho hs hc proj hJ hk hN hr A' y
  exact h.exact_of_imaginary t ht (hR₀ _ _ ha ha' hu hu') R hR

end Langlands.KazhdanPatterson.RankTwoMoments
