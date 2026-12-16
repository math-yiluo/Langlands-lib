import Langlands.Covering.KazhdanPatterson.KPRankTwoHeckeCutoff
import Langlands.Global.AdelicEisensteinFiniteCompactOperatorComparison
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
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
open scoped Real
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
private local instance (fam : StandardParabolicFamily F G) (S : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := (fam.standardPresentation S).mono_groupHom_f
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
local notation "S₀" => familyIndex (Fam) J

/-- Evaluation at a fixed imaginary parameter by meromorphic continuation
of the series of one fixed section. -/
def IsEisensteinValue (v : H → ℂ) (x : RealCharacterParameter F P[J]) (g : H) (z : ℂ) : Prop :=
  ∃ (f : Λ → ℂ) (U : Set Λ), IsMeromorphicInCoordinatesOn f U ∧
    imaginaryParameter F P[J] x ∈ U ∧ f (imaginaryParameter F P[J] x) = z ∧
    ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam →
      f lam = (hK J).eisensteinSeries v lam g

local notation "Val" => IsEisensteinValue hG hi D J hK
local notation "im" => imaginaryParameter F P[J]
local notation "Reg" => IsStandardRegularParameter (ν := ν) D J.roots

include hν in
/-- A scalar relation at one parameter only needs to hold for the two
sections at that parameter. -/
theorem IsEisensteinValue.scalar {v w : H → ℂ} {x : RealCharacterParameter F P[J]}
    {g : H} {z z' c : ℂ} (hv : Val v x g z) (hw : Val w x g z') (he : ∀ y, w y = c * v y) :
    z' = c * z := by
  obtain ⟨f, U, hf, hu, hz, R, hR⟩ := hv
  obtain ⟨f', U', hf', hu', hz', R', hR'⟩ := hw
  have hfin : FiniteDimensional ℂ Λ := hf.1
  let e := (Module.finBasis ℂ Λ).equivFun.symm
  have hj : J.roots ⊆ simpleRelativeRoots i ν := (S₀).property
  let M := max R R'
  obtain ⟨lam, hl⟩ := exists_isStandardRegularParameter hG hi hν D hj M
  have ho : {s | Reg M (e s)}.Nonempty := ⟨e.symm lam, by simpa only [mem_ofPred_eq,
    LinearEquiv.apply_symm_apply] using hl⟩
  rw [← hz', ← hz, mul_comm]
  refine hf'.eqOn_of_eqOn_open (hf.mul_const' hf.isOpenDenseInCoordinates c) e
    (isOpen_setOf_isStandardRegularParameter hi D M e) ho ?_ ⟨hu', hu⟩
  intro s hs'
  change f' (e s) = f (e s) * c
  rw [hR' _ (fun a ha hn => (le_max_right R R').trans_lt (hs'.1 a ha hn)),
    hR _ (fun a ha hn => (le_max_left R R').trans_lt (hs'.1 a ha hn))]
  unfold IsIwasawaCompact.eisensteinSeries
  rw [← tsum_mul_right]
  apply tsum_congr
  intro q
  simp only [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist, he]
  ring

include hν in
/-- Freeze the inducing coefficients at the given point before continuing.
At that point the resulting series has the value of the original family. -/
theorem StandardExpansion.value (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    {v : H → ℂ} {f : C_c(H, ℂ)} {B : Λ → H → ℂ}
    (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
    (x : RealCharacterParameter F P[J]) (g : H) :
    Val ((hK J).inducedConvolution (im x) f v) x g (B (im x) g) := by
  let fam := Fam
  let I := S₀
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  let r := fam.standardPresentation I
  let hA := fam.isSplitTorus_splitComponent I
  let hT := fam.isSplitTorus_torus
  have hfin : FiniteDimensional ℂ Λ := (A.hE g).1
  let e := (Module.finBasis ℂ Λ).equivFun.symm
  obtain ⟨E, U, hU, hE, hreg⟩ := eisensteinImaginaryContinuationBridge eisensteinMeromorphicContinuation
    eisensteinImaginaryAxisHolomorphy eisensteinAbsoluteConvergence F G _ _ _ _ (fam.p I) (fam.iU I)
    (fam.l I) (fam.a I) r hA hT hG (fam.isUnipotentRadical I) K (hK J) rho hs hc hk hr A.m A.vec A.hvec
  choose R hR using hreg
  choose R' hR' using fun j => eisensteinAbsoluteConvergence.exists_summable_eisensteinTerm r hA hT hG
    (fam.isUnipotentRadical I) (hK J) rho hs hc hk hr (A.hvec j).1
  obtain ⟨R₁, hR₁⟩ := (finite_range R).bddAbove
  obtain ⟨R₂, hR₂⟩ := (finite_range R').bddAbove
  obtain ⟨R₃, hR₃⟩ := standardThreshold hG hi hν D J (max R₁ R₂)
  have hs₁ (j) (lam) (h : Reg R₃ lam) : E j lam = (hK J).eisensteinSeries (A.vec j) lam :=
    hR j lam (fun a ha => ((hR₁ (mem_range_self j)).trans (le_max_left _ _)).trans_lt (hR₃ lam h a ha))
  have hs₂ (j) (lam) (h : Reg R₃ lam) : Summable ((hK J).eisensteinTerm (A.vec j) lam g) :=
    hR' j lam (fun a ha => ((hR₂ (mem_range_self j)).trans (le_max_right _ _)).trans_lt (hR₃ lam h a ha)) g
  let a := fun j => A.b j (im x)
  let S := ⋂ _j : Fin A.m, U
  have hd : IsOpenDenseInCoordinates S := isOpenDenseInCoordinates_iInter fun j =>
    (hE j g).isOpenDenseInCoordinates
  have hx : im x ∈ S := mem_iInter.mpr fun _ => hU ⟨_, rfl⟩
  refine ⟨fun lam => ∑ j, a j * E j lam g, S, ?_, hx, ?_, R₃, fun lam h => ?_⟩
  · apply isMeromorphicInCoordinatesOn_sum' (X := Λ) Finset.univ hd
    intro j _
    exact ((Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const (X := Λ) (a j)).mul (hE j g)).congr_mono hd
      (fun _ h => ⟨mem_univ _, mem_iInter.mp h j⟩) (fun _ _ => rfl)
  · obtain ⟨R₀, hR₀⟩ := A.hser
    let M := max R₀ R₃
    obtain ⟨lam, hl⟩ := exists_isStandardRegularParameter hG hi hν D I.property M
    have ho : {s | Reg M (e s)}.Nonempty := ⟨e.symm lam, by simpa only [mem_ofPred_eq,
      LinearEquiv.apply_symm_apply] using hl⟩
    symm
    refine eqOn_meromorphic_sum_of_eqOn_open e (A.hE g) (fun j => hE j g) A.hb
      (isOpen_setOf_isStandardRegularParameter hi D M e) ho ?_ ⟨A.him ⟨_, rfl⟩, hx⟩
    intro s hs'
    rw [hR₀ _ (fun b hb hn => (le_max_left R₀ R₃).trans_lt (hs'.1 b hb hn))]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hs₁ j _ (fun b hb hn => (le_max_right R₀ R₃).trans_lt (hs'.1 b hb hn))]
  · rw [A.hconv, (hK J).eisensteinSeries_sum_mul A.vec a lam g (fun j => hs₂ j lam h)]
    exact Finset.sum_congr rfl fun j _ => by rw [hs₁ j lam h]

variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))

include hν in
/-- A word acting by a scalar on the induced convolution acts by the
same scalar on the convolved series along the relative line. -/
theorem LineWordAction.of_induced (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    {Ix W : Type} {φ : Ix → H → ℂ} {E : Ix → Λ → H → ℂ} {u : C_c(H, ℂ)}
    {U : List (W × ℕ × ℤ) → C_c(H, ℂ)} {z : Ix → ℝ → W → Pair}
    (ha : ∀ (j : Ix) (f : C_c(H, ℂ)), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f →
      ∃ B : Λ → H → ℂ, Nonempty (StandardExpansion hG hi D J hK rho hs hc proj (φ j) f B) ∧
        ∀ t : RealCharacterParameter F P[J], ∀ g,
          rightConvolution F G f (E j (im t)) g = B (im t) g)
    (hu : IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) u)
    (hU : ∀ l, IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) (U l))
    (hz : ∀ l j (t : ℝ) y, let x := im (er (fun _ => t)).val
      (hK J).inducedConvolution x (U l) (φ j) y =
        word l (z j t) * (hK J).inducedConvolution x u (φ j) y) :
    LineWordAction hG hi J er E u U z := by
  intro l j t g
  obtain ⟨B, ⟨A⟩, he⟩ := ha j u hu
  obtain ⟨B', ⟨A'⟩, he'⟩ := ha j (U l) (hU l)
  dsimp only
  rw [he', he]
  exact IsEisensteinValue.scalar hG hi hν D J hK
    (A.value hG hi hν D J hK rho hs hc proj hk hr _ g)
    (A'.value hG hi hν D J hK rho hs hc proj hk hr _ g) (hz l j t)

end Langlands.KazhdanPatterson.RankTwoMoments
