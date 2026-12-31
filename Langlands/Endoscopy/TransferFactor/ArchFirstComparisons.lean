import Langlands.Endoscopy.TransferFactor.ArchComparisonSteps
import Langlands.Endoscopy.TransferFactor.ArchADataChange

/-! # Uniqueness of the pairing terms and changes of auxiliary data at infinity -/

noncomputable section

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- When the centralizer of `γ_T` in `G(K)` lies in `T(K)`, `Δ_III₁` has at most one value. -/
theorem isDeltaIIIOneValue_unique [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
    (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (hreg : CentralizerLeTorus F K a γT)
    {v v' : ℂˣ} (hv : IsDeltaIIIOneValue F K a γG γT sT v)
    (hv' : IsDeltaIIIOneValue F K a γG γT sT v') : v = v' := by
  obtain ⟨c, κ, hc, hκ, hval⟩ := hv
  obtain ⟨c', κ', hc', hκ', hval'⟩ := hv'
  have hκe : κ = κ' := Subtype.ext (hκ.trans hκ'.symm)
  subst hκe
  have hce := isInvariantClass_unique F K a γG γT hreg hc hc'
  subst hce
  exact inv_injective
    ((existsUnique_hasSignValue F K a.scTorus a.scPreimage_isTorus κ c).unique hval hval')

/-- `DeltaIIIOneValueEqStatement`: the chosen value `deltaIIIOne` is a value, and values are
unique. -/
theorem deltaIIIOneValueEq : DeltaIIIOneValueEqStatement.{u} := by
  intro F K _ _ _ _ _ _ G a γG γT sT v hreg hv
  exact isDeltaIIIOneValue_unique F K a γG γT sT hreg
    (isDeltaIIIOneValue_deltaIIIOne F K a γG γT sT ⟨v, hv⟩) hv

end Langlands.Endoscopy.TransferFactor.Arch

end

section

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

open LocalDuality AlgebraicFundamentalGroup

set_option backward.isDefEq.respectTransparency false

universe u

section

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (a : Choice F G) [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
  (d : GaloisPinningData F K a.cover)

private local instance {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap F K))
  infer_instance

local notation "R" => rootFinset K a.inclusion
local notation "p" => ADataChange.pull a K
local notation "ρ" => characterLattice.galoisRepresentation F K a.torus
local notation "ρsc" => characterLattice.galoisRepresentation F K a.scTorus

omit [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
private theorem pull_aData (hG : IsConnectedReductive G)
    {A : splitCharacters F K a.torus → Kˣ} {B : splitCharacters F K a.scTorus → Kˣ}
    (ha : IsADatum ρ R A) (hB : ∀ x ∈ R, B (p x) = A x) :
    IsADatum ρsc ((R).image p) B := by
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1
  have hR := rootFinset_isGaloisRootSet hG a.isMaximal hsplit
  constructor
  · intro σ β hβ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hβ
    have hcomm : ρsc σ (p x) = p (ρ σ x) :=
      characterLattice.galoisRepresentation_precompose F K a.scToTorus σ x
    rw [hcomm, hB _ (hR.galois_mem σ _ hx), hB x hx]
    exact ha.galois σ x hx
  · intro β hβ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hβ
    rw [← map_neg p x, hB _ (hR.neg_mem _ hx), hB x hx]
    exact ha.neg x hx

variable {I : Type u} [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K))

set_option maxHeartbeats 800000 in
private theorem mem_pulled_roots (hG : IsConnectedReductive G)
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P)
    (h : affinePoints a.cover (CommAlgCat.of F K))
    (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
    (he : IsConjugatingIso d a.scInclusion h e) (j : d.rootIndex) :
    transportedRoot d e j ∈ (R).image p := by
  have hC := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth a.cover.X.hom := hC.smooth
  have hi := a.scInclusion_isMaximalTorus
  have hmax := (maximalTorusBaseChange F K a.cover a.scTorus a.scInclusion hi.1 hi.2.1).mp hi
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.scTorus hi.1
  have hCK := hC.baseChange_fieldPoint (algebraBaseMap F K)
  obtain ⟨J, _, Q, hQ, _⟩ := rootDatumExistence K _ hCK _ hsplit _ hmax
  obtain ⟨v, hv⟩ := scRootPullback F K G hG a I J P Q hP hQ
  obtain ⟨w, hw⟩ := conjugatingIsoRoots F K a.cover hC d a.scTorus a.scInclusion hi h e he J Q hQ
  let i := v.symm (w j)
  refine Finset.mem_image.mpr ⟨P.root i, ?_, ?_⟩
  · have hT := isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1
    apply (mem_rootFinset (roots_baseChange_finite hG a.inclusion hT)).mpr
    have hrange : Set.range P.root = rootSet K a.inclusion := hP.2.1
    rw [← hrange]
    exact ⟨i, rfl⟩
  · rw [(hw j).1]
    simpa only [i, v.apply_symm_apply] using (hv i).1

variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual
variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]

set_option maxHeartbeats 1200000 in
theorem IsDeltaIValue.unique_of_rootDatum (hG : IsConnectedReductive G)
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P)
    {A : splitCharacters F K a.torus → Kˣ} {sT : Multiplicative (a.lattice K) →* ℂˣ}
    {v v' : ℂˣ} (hv : IsDeltaIValue F K a d A sT v) (hv' : IsDeltaIValue F K a d A sT v') :
    v = v' := by
  obtain ⟨hd, ha, B, c, κ, hB, hc, hκ, hp⟩ := hv
  obtain ⟨_, _, B', c', κ', hB', hc', hκ', hp'⟩ := hv'
  have hBB' : ∀ β ∈ (R).image p, B' β = B β := by
    intro β hβ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hβ
    exact (hB' x hx).trans (hB x hx).symm
  obtain ⟨n, hn⟩ := canonicalTitsProduct K _ d.toSplitPinning
  have ha' := titsWordComparison.1 K _ d.toSplitPinning n hn
  obtain ⟨ht, hgal⟩ := titsWordComparison.2 simpleTitsComparison F K a.cover d hd n hn
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Infinite K := _root_.infinite_of_isSepClosed K
  have heq := Splitting.compare_classes d n pinnedNormalizerCosets hd
    a.scInclusion_isMaximalTorus hn ha' ht hgal ((R).image p)
    (mem_pulled_roots a d P hG hP) B B' (pull_aData a hG ha hB) hBB' hc hc'
  have hk : κ = κ' := Subtype.ext (hκ.trans hκ'.symm)
  subst c' κ'
  obtain ⟨f, hf, _⟩ := (signDuality F K a.scTorus a.scPreimage_isTorus).1.2.2.2
  exact ((hf κ c v).mpr hp).symm.trans ((hf κ c v').mpr hp')

end

namespace Weil
variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

set_option maxHeartbeats 800000 in
theorem deltaIChoiceValueEq : DeltaIChoiceValueEqStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH hdata γH γG c _ hc v hv
  let a := choiceWithTorus a₀ c.inclusion c.isMaximal
  exact IsDeltaIValue.unique_of_rootDatum a dsc c.rootDatum hdata.reductive hc.rootDatum
    (isDeltaIValue_deltaI F K a dsc c.aData c.sT ⟨v, hv⟩) hv

end Weil

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Proof of `Weil.ChoiceCentralizerLeTorusStatement`. -/
theorem choiceCentralizerLeTorus : Weil.ChoiceCentralizerLeTorusStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH hdata
    γH γG c hreg hc
  obtain ⟨T'', i'', hi'', hcent⟩ := hreg
  obtain ⟨v, cls, κ, ⟨z, hz, ⟨h, hh, -⟩, -⟩, -, -⟩ := hc.deltaIIIOne
  have : Smooth G.X.hom := hdata.reductive.smooth
  exact centralizer_le_torusPoints_of_conj c.inclusion c.isMaximal i'' hi'' _ _ _ hcent hh

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

open Classical in
/-- Langlands–Shelstad's a-data step of Theorem 3.7.A from the change of `Δ_I` (Lemma 3.2.C), for
the data `TransferFactor.Weil.IsQuasiSplitTransferData`: `Δ_I` is multiplied by `∏ χ_α(b_α)` and `Δ_II` by its
inverse (Lemma 3.3.C, `deltaII_aDataChange`), and `Δ_III₁`, `Δ_III₂`, `Δ_IV` do not involve the
`a`-data. -/
theorem deltaZeroADataChangeReduction : Weil.DeltaZeroADataChangeReductionStatement.{u} := by
  unfold Weil.DeltaZeroADataChangeReductionStatement Weil.DeltaZeroADataChangeStatement
  intro hI F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH v
    hdata γH γG c aData hreg hc hc'
  have hroots : Set.range c.rootDatum.root = rootSet K c.inclusion := hc.rootDatum.2.1
  have hfin : (rootSet K c.inclusion).Finite := by
    rw [← hroots]
    exact Set.finite_range _
  have hRgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinset K c.inclusion,
      characterLattice.galoisRepresentation F K c.torus σ α ∈ rootFinset K c.inclusion := by
    intro σ α hα
    rw [mem_rootFinset hfin] at hα ⊢
    exact (mem_roots_galois_iff F K c.inclusion σ α).2 hα
  have hRneg : ∀ α ∈ rootFinset K c.inclusion, -α ∈ rootFinset K c.inclusion := by
    intro α hα
    rw [mem_rootFinset hfin, ← hroots] at hα ⊢
    exact c.rootDatum.neg_mem_range_root_iff.2 hα
  have hRHneg : ∀ α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      -α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro α hα
    rw [← Finset.mem_coe, ← hc.rootsH] at hα ⊢
    exact c.rootDatumH.neg_mem_range_root_iff.2 hα
  have hgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinset K c.inclusion \
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      characterLattice.galoisRepresentation F K c.torus σ α ∈ rootFinset K c.inclusion \
        rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro σ α hα
    rw [Finset.mem_sdiff] at hα ⊢
    refine ⟨hRgal σ α hα.1, fun h => hα.2 ?_⟩
    have := rootFinsetFrom_galois hfin σ⁻¹ h
    rwa [Representation.inv_self_apply] at this
  have hneg : ∀ α ∈ rootFinset K c.inclusion \
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      -α ∈ rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro α hα
    rw [Finset.mem_sdiff] at hα ⊢
    exact ⟨hRneg α hα.1, fun h => hα.2 (by simpa using hRHneg _ h)⟩
  set X := aDataChangeFactor (characterLattice.galoisRepresentation F K c.torus)
    (rootFinset K c.inclusion) (rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
    c.chi c.aData aData with hX
  have hII : deltaIIOf K c.inclusion c.inclusionH c.embedding aData c.chi c.point =
      deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point * ((X⁻¹ : ℂˣ) : ℂ) :=
    deltaII_aDataChange hc.aDatum hc'.aDatum hc.chiDatum
      (isRationalPoint_pointValues F K c.torus _) hgal hneg
  have hI' : deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc aData c.sT =
      deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT * X :=
    hI F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c aData hreg hc hc'
  have key : ∀ A B x y d₁ d₂ d₃ : ℂ, x * y = 1 →
      A * B * d₁ * d₂ * d₃ = A * x * (B * y) * d₁ * d₂ * d₃ := by
    intro A B x y d₁ d₂ d₃ h
    linear_combination (-(A * B * d₁ * d₂ * d₃)) * h
  simp only [deltaZero]
  rw [hI', hII, Units.val_mul]
  exact key _ _ _ _ _ _ _ (Units.mul_inv X)

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad Lemma 3.2.C from the change of the values of `Δ_I` and the uniqueness of
the value, for the data `TransferFactor.Weil.IsQuasiSplitTransferData`. -/
theorem deltaIADataChangeFromValue : Weil.DeltaIADataChangeFromValueStatement.{u} := by
  unfold Weil.DeltaIADataChangeFromValueStatement Weil.DeltaIADataChangeStatement
  intro hEq hVal F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    hdata γH γG c aData hreg hc hc'
  have h₀ := isDeltaIValue_deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData
    c.sT hc.deltaI
  have h₁ := hVal F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c aData hreg
    hc hc' _ h₀
  exact hEq F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
    { c with aData := aData } hreg hc' _ h₁

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

open Langlands.GroupScheme Multiplicative

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem deltaIValueADataChange : DeltaIValueADataChangeStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH hdata γH γG c A' _ hc hc' v hv
  obtain ⟨_, hgal, _, _, _, _, ⟨hG, hH, _⟩, _⟩ := hc.deltaIIITwo
  obtain ⟨v', hv'⟩ := hc'.deltaI
  refine ADataChange.arch_value (a := choiceWithTorus a₀ c.inclusion c.isMaximal)
    (d := dsc) (A' := A') (v' := v') c.rootDatum scRootPullback hdata.reductive hc.rootDatum
    hgal ?_ hc.chiDatum hv hv'
  intro i
  exact (mem_endoscopic_roots_iff D hG hH hc.rootSubpairing hc.sT i).symm.trans
    (Set.ext_iff.mp hc.rootsH _)

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj
open Multiplicative

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

namespace Weil

open Classical in
/-- Langlands–Shelstad's χ-data step of Theorem 3.7.A (Lemmas 3.3.D and 3.5.A), for the data of
`TransferFactor.Weil.IsQuasiSplitTransferData`. Replacing the χ-data `χ` by `χ'` multiplies `Δ_II` by
`U = ∏ (χ'/χ)_α(·)` over the `α ∈ Λ` outside `H` (`deltaII_chiChange`, whose orbit hypothesis
comes from the field `denseRange`; both factors are `0` if `α(γ) = 1` for a root `α` outside `H`).
It multiplies `Δ_III₂` by `U⁻¹`: the cocycle `a` of LS §3.5 for `χ` becomes `z_H · a · z_G⁻¹`
(`IsDeltaIIITwoCocycle.chiChange`, LS (2.6.3)), the value for `χ'` is `⟨z_H · a · z_G⁻¹, γ⟩` by
`Weil.DeltaIIITwoChoiceValueEqStatement`, `a` is a 1-cocycle by
`Weil.DeltaIIITwoChoiceCocycleClassStatement`, and `⟨z_G, γ⟩ = U ⟨z_H, γ⟩` by the field `orbit` of
`Toral.IsTorusCorrespondence` at the torus `c.torus`. `Δ_I`, `Δ_III₁` and `Δ_IV` do not involve the
χ-data. -/
theorem deltaZeroChiDataChangeReduction : Weil.DeltaZeroChiDataChangeReductionStatement.{u} := by
  unfold Weil.DeltaZeroChiDataChangeReductionStatement Weil.DeltaZeroChiDataChangeStatement
  intro hval hcoc F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
    sH v hdata γH γG c chi weilChi hreg hc hc'
  -- The roots of `T` in `G` and those coming from `H`.
  have hroots : Set.range c.rootDatum.root = rootSet K c.inclusion := hc.rootDatum.2.1
  have hfin : (rootSet K c.inclusion).Finite := by
    rw [← hroots]
    exact Set.finite_range _
  have hRgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinset K c.inclusion,
      characterLattice.galoisRepresentation F K c.torus σ α ∈ rootFinset K c.inclusion := by
    intro σ α hα
    rw [mem_rootFinset hfin] at hα ⊢
    exact (mem_roots_galois_iff F K c.inclusion σ α).2 hα
  have hRneg : ∀ α ∈ rootFinset K c.inclusion, -α ∈ rootFinset K c.inclusion := by
    intro α hα
    rw [mem_rootFinset hfin, ← hroots] at hα ⊢
    exact c.rootDatum.neg_mem_range_root_iff.2 hα
  have hRHneg : ∀ α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      -α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro α hα
    rw [← Finset.mem_coe, ← hc.rootsH] at hα ⊢
    exact c.rootDatumH.neg_mem_range_root_iff.2 hα
  have hRHgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      characterLattice.galoisRepresentation F K c.torus σ α ∈
        rootFinsetFrom K c.inclusion c.inclusionH c.embedding :=
    fun σ _ hα => rootFinsetFrom_galois hfin σ hα
  have hRH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding ⊆ rootFinset K c.inclusion :=
    fun _ hα => (Finset.mem_filter.1 hα).1
  have hPR : pairingRootFinset c.rootDatum = rootFinset K c.inclusion := by
    ext α
    rw [mem_rootFinset hfin, ← hroots]
    simp [pairingRootFinset]
  have hPRH : pairingRootFinset c.rootDatumH =
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    ext α
    rw [← Finset.mem_coe (s := rootFinsetFrom K c.inclusion c.inclusionH c.embedding),
      ← hc.rootsH]
    simp [pairingRootFinset]
  have hγ : IsRationalPoint (characterLattice.galoisRepresentation F K c.torus)
      (pointValues F K c.torus c.image) := isRationalPoint_pointValues F K c.torus c.image
  -- `Δ_III₂` for `χ`: a cocycle `a` with `Δ_III₂ = ⟨a, γ⟩`; `a` is a 1-cocycle.
  obtain ⟨hgp, hgpH, hsub, hpair, a, ha, hva⟩ :=
    isDeltaIIITwoValue_deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH
      hc.deltaIIITwo
  have hacoc := (hcoc F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg
    hc).1 a ha
  obtain ⟨-, -, _, _, hG, hH, -⟩ := id ha
  obtain ⟨hWG, -⟩ := hG
  obtain ⟨hWH, -⟩ := hH
  -- The Weil forms of `χ'` are Weil-side χ-data, by the admissibility of the choices for `χ'`.
  obtain ⟨_, -, -, -, -, _, ha', -⟩ := hc'.deltaIIITwo
  obtain ⟨-, -, _, _, hG', hH', -⟩ := ha'
  obtain ⟨hW'G₀, -⟩ := hG'
  obtain ⟨hW'H₀, -⟩ := hH'
  have hW'G : IsWeilChiDatum q (characterLattice.galoisRepresentation F K c.torus)
      (pairingRootFinset c.rootDatum) weilChi := hW'G₀
  have hW'H : IsWeilChiDatum q (characterLattice.galoisRepresentation F K c.torus)
      (pairingRootFinset c.rootDatumH) weilChi := hW'H₀
  -- LS (2.6.3): the cocycle `z_H · a · z_G⁻¹` for `χ'`, and its value.
  obtain ⟨Λ, S, v₀, v₁, ΛH, SH, v₀H, v₁H, hΛ, hΛH, ha''⟩ :=
    IsDeltaIIITwoCocycle.chiChange D ha hW'G hW'H
  have hIII : deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH =
      pair c.torus _ (Abelianization.of c.image) :=
    hval F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
      { c with chi := chi, weilChi := weilChi } hreg hc' _ ⟨hgp, hgpH, hsub, hpair, _, ha'', rfl⟩
  rw [hPR] at hWG hW'G hΛ
  rw [hPRH] at hWH hW'H hΛH
  -- The orbit cochains are 1-cocycles.
  have hZG : ∀ α ∈ Λ, IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus)
      (orbitCochain q (characterLattice.galoisRepresentation F K c.torus)
        c.rootDatum.toLinearMap (fun β w => weilChi β w / c.weilChi β w) α (S α) (v₀ α)
        (v₁ α)) := fun α hα =>
    orbitCochain_isDualCocycle q _ _ _ hgp.pairing
      (isChiQuotientAt_div hWG hW'G (hΛ.subset hα)) (hΛ.transversal α hα) (hΛ.v₀_mem α hα)
      (hΛ.pm_transversal α hα)
  have hZH : ∀ α ∈ ΛH, IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus)
      (orbitCochain q (characterLattice.galoisRepresentation F K c.torus)
        c.rootDatumH.toLinearMap (fun β w => weilChi β w / c.weilChi β w) α (SH α) (v₀H α)
        (v₁H α)) := fun α hα =>
    orbitCochain_isDualCocycle q _ _ _ hgpH.pairing
      (isChiQuotientAt_div hWH hW'H (hΛH.subset hα)) (hΛH.transversal α hα)
      (hΛH.v₀_mem α hα) (hΛH.pm_transversal α hα)
  -- The factors of LS Lemma 3.5.A, and the pairings of the orbit cochains with `γ`.
  obtain ⟨V, hV⟩ : ∃ V : splitCharacters F K c.torus → ℂˣ,
      V = chiChangeValue (characterLattice.galoisRepresentation F K c.torus) c.aData
        (fun β y => chi β y / c.chi β y) (pointValues F K c.torus c.image) := ⟨_, rfl⟩
  have hpG : ∀ α ∈ Λ, pair c.torus (orbitCochain q
      (characterLattice.galoisRepresentation F K c.torus) c.rootDatum.toLinearMap
        (fun β w => weilChi β w / c.weilChi β w) α (S α) (v₀ α) (v₁ α))
        (Abelianization.of c.image) = V α := by
    intro α hα
    rw [hV, hc.rootDatum.1]
    exact hdata.correspondence.pair_orbitCochain_div c.torus c.isMaximal.1
      hc.aDatum hc.chiDatum hc'.chiDatum
      hc.chi_weilChi hc'.chi_weilChi hWG hW'G (hΛ.subset hα) (hΛ.transversal α hα)
      (hΛ.v₀_mem α hα) (hΛ.pm_transversal α hα) c.image
  have hpH : ∀ α ∈ ΛH, pair c.torus (orbitCochain q
      (characterLattice.galoisRepresentation F K c.torus) c.rootDatumH.toLinearMap
        (fun β w => weilChi β w / c.weilChi β w) α (SH α) (v₀H α) (v₁H α))
        (Abelianization.of c.image) = V α := by
    intro α hα
    rw [hV, hsub.pairing, hc.rootDatum.1]
    exact hdata.correspondence.pair_orbitCochain_div c.torus c.isMaximal.1
      hc.aDatum hc.chiDatum hc'.chiDatum
      hc.chi_weilChi hc'.chi_weilChi hWG hW'G (hRH (hΛH.subset hα))
      (hΛH.transversal α hα) (hΛH.v₀_mem α hα) (hΛH.pm_transversal α hα) c.image
  -- The roots of `Λ` from `H` contribute `⟨z_H, γ⟩`.
  have hVc : ∀ α ∈ rootFinset K c.inclusion, ∀ β,
      IsPMConj q (characterLattice.galoisRepresentation F K c.torus) β α → V β = V α := by
    intro α hα β h
    rw [hV]
    exact chiChangeValue_of_isPMConj hc.aDatum hc.chiDatum hc'.chiDatum hγ hRgal hα h
  have hsplit : ∏ α ∈ Λ, V α = (∏ α ∈ ΛH, V α) *
      ∏ α ∈ Λ with α ∉ rootFinsetFrom K c.inclusion c.inclusionH c.embedding, V α := by
    rw [← Finset.prod_filter_mul_prod_filter_not Λ
        (· ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding) V,
      hΛ.prod_filter_mem_eq hΛH hRH (fun w => hRHgal (q w)) hRHneg V hVc]
  -- LS Lemma 3.5.A: `Δ_III₂` is multiplied by `U⁻¹`.
  have key₃ : ∀ x y z : ℂˣ, x * y * (x * z)⁻¹ = y * z⁻¹ := fun x y z => by
    rw [mul_inv, mul_comm x y, mul_assoc, mul_inv_cancel_left]
  have hIII' : (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ) =
      (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ) *
      (((∏ α ∈ Λ with α ∉ rootFinsetFrom K c.inclusion c.inclusionH c.embedding, V α)⁻¹ : ℂˣ) :
        ℂ) := by
    rw [hIII, hva, hpair.map_mul _ _ ((isDualCocycle_prod ΛH hZH).mul hacoc)
        (isDualCocycle_prod Λ hZG).inv,
      hpair.map_mul _ _ (isDualCocycle_prod ΛH hZH) hacoc,
      hpair.map_inv (isDualCocycle_prod Λ hZG),
      hpair.map_prod ΛH hZH, hpair.map_prod Λ hZG, MonoidHom.mul_apply, MonoidHom.mul_apply,
      MonoidHom.inv_apply, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply,
      Finset.prod_congr rfl hpG, Finset.prod_congr rfl hpH, hsplit, ← Units.val_mul, key₃]
  -- LS Lemma 3.3.D, and the conclusion.
  by_cases h0 : ∃ β ∈ rootFinset K c.inclusion \
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      rootArgument c.aData (pointValues F K c.torus c.image) β = 0
  · obtain ⟨β, hβ, h⟩ := h0
    have e₁ : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point = 0 :=
      deltaII_eq_zero hc.aDatum hγ c.chi hβ h
    have e₂ : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData chi c.point = 0 :=
      deltaII_eq_zero hc.aDatum hγ chi hβ h
    have key₀ : ∀ A B B' C E E' Z : ℂ, B = 0 → B' = 0 →
        A * B * C * E * Z = A * B' * C * E' * Z := by
      intro A B B' C E E' Z hB hB'
      rw [hB, hB']
      simp
    simp only [deltaZero]
    exact key₀ _ _ _ _ _ _ _ e₁ e₂
  · have h0' : ∀ β ∈ rootFinset K c.inclusion \
        rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
        rootArgument c.aData (pointValues F K c.torus c.image) β ≠ 0 :=
      fun β hβ h => h0 ⟨β, hβ, h⟩
    have hII' : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData chi c.point =
        deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point *
          ((∏ α ∈ Λ with α ∉ rootFinsetFrom K c.inclusion c.inclusionH c.embedding, V α : ℂˣ) :
            ℂ) := by
      rw [hV]
      exact deltaII_chiChange
        (fun σ β => characterLattice.exists_galoisRepresentation_eq_of_denseRange
          hdata.denseRange c.torus c.isMaximal.1 σ β)
        hc.aDatum hc.chiDatum hc'.chiDatum hγ hΛ hRneg hRHgal hRHneg h0'
    have key : ∀ A B B' C E E' Z x y : ℂ, x * y = 1 → B' = B * x → E' = E * y →
        A * B * C * E * Z = A * B' * C * E' * Z := by
      intro A B B' C E E' Z x y h hB hE
      rw [hB, hE]
      linear_combination (-(A * B * C * E * Z)) * h
    simp only [deltaZero]
    exact key _ _ _ _ _ _ _ _ _ (Units.mul_inv _) hII' hIII'

end Weil

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

theorem deltaZeroIndependenceReduction : Weil.DeltaZeroIndependenceReductionStatement.{u} := by
  intro hT hS hA hX F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH v hdata γH γG c c' hreg hc hc'
  obtain ⟨aData₀, chi₀, weilChi₀, sT₀, rd₀, b₀, rdH₀, bH₀, dt₀, rh₀, rhH₀, hc₀, heq⟩ :=
    hT F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hdata γH γG c c' hreg hc hc'
  -- `c₁`: the `a`-data of `c'`, the other choices from the transported choices `c₀`.
  have hc₁ : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c' with
        chi := chi₀, weilChi := weilChi₀, sT := sT₀,
        rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
        dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } := by
    obtain ⟨-, hd', ha', aSc', cl', -, haSc', hcl', -, -⟩ := hc'.deltaI
    obtain ⟨-, -, -, -, -, κ₀, -, -, hκ₀, -⟩ := hc₀.deltaI
    exact
      { rational := hc₀.rational
        admissible := hc₀.admissible
        point := hc₀.point
        aDatum := hc'.aDatum
        chiDatum := hc₀.chiDatum
        chi_weilChi := hc₀.chi_weilChi
        rootDatum := hc₀.rootDatum
        rootSubpairing := hc₀.rootSubpairing
        rootsH := hc₀.rootsH
        dualTorus_eq := hc₀.dualTorus_eq
        sT := hc₀.sT
        deltaI := exists_isDeltaIValue F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) dsc
          c'.aData sT₀ hd' ha' aSc' haSc' cl' hcl' κ₀ hκ₀
        deltaIIIOne := hc₀.deltaIIIOne
        deltaIIITwo := hc₀.deltaIIITwo }
  -- `c₂`: the `a`-data and χ-data of `c'`, the other choices from `c₀`.
  have hc₂ : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c' with
        sT := sT₀, rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
        dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } := by
    obtain ⟨-, hgal, hgalH, hsub, hpair, cc₀, ⟨hspl, hsplH, cG₀, cH₀,
      ⟨-, Λ, S, u₀, u₁, hΛ, hw⟩, ⟨-, ΛH, SH, u₀H, u₁H, hΛH, hwH⟩, hrel⟩, -⟩ := hc₀.deltaIIITwo
    obtain ⟨-, -, -, -, -, -, ⟨-, -, -, -, ⟨hχ, -⟩, ⟨hχH, -⟩, -⟩, -⟩ := hc'.deltaIIITwo
    have hR : pairingRootFinset rd₀ = pairingRootFinset c'.rootDatum :=
      pairingRootFinset_eq_of_range_eq (hc₀.rootDatum.2.1.trans hc'.rootDatum.2.1.symm)
    have hRH : pairingRootFinset rdH₀ = pairingRootFinset c'.rootDatumH :=
      pairingRootFinset_eq_of_range_eq (hc₀.rootsH.trans hc'.rootsH.symm)
    -- The change of the χ-data cochains `r_p`, for `G` and for `H`.
    let aG : W → Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) →* ℂˣ := fun w =>
      chiCochain q (characterLattice.galoisRepresentation F K c'.torus) rd₀.toLinearMap
          (pairingRootFinset rd₀) c'.weilChi (basePositive rd₀ b₀) Λ S u₀ u₁ w *
        (chiCochain q (characterLattice.galoisRepresentation F K c'.torus) rd₀.toLinearMap
          (pairingRootFinset rd₀) weilChi₀ (basePositive rd₀ b₀) Λ S u₀ u₁ w)⁻¹
    let aH : W → Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) →* ℂˣ := fun w =>
      chiCochain q (characterLattice.galoisRepresentation F K c'.torus) rdH₀.toLinearMap
          (pairingRootFinset rdH₀) c'.weilChi (basePositive rdH₀ bH₀) ΛH SH u₀H u₁H w *
        (chiCochain q (characterLattice.galoisRepresentation F K c'.torus) rdH₀.toLinearMap
          (pairingRootFinset rdH₀) weilChi₀ (basePositive rdH₀ bH₀) ΛH SH u₀H u₁H w)⁻¹
    refine
      { rational := hc₀.rational
        admissible := hc₀.admissible
        point := hc₀.point
        aDatum := hc'.aDatum
        chiDatum := hc'.chiDatum
        chi_weilChi := hc'.chi_weilChi
        rootDatum := hc₀.rootDatum
        rootSubpairing := hc₀.rootSubpairing
        rootsH := hc₀.rootsH
        dualTorus_eq := hc₀.dualTorus_eq
        sT := hc₀.sT
        deltaI := hc₁.deltaI
        deltaIIIOne := hc₀.deltaIIIOne
        deltaIIITwo := ?_ }
    refine ⟨_, hgal, hgalH, hsub, hpair, fun w => aH w * cc₀ w * (aG w)⁻¹,
      ⟨hspl, hsplH, fun w => dt₀ (aG w) * cG₀ w, fun w => dt₀ (aH w) * cH₀ w,
        ⟨hR ▸ hχ, Λ, S, u₀, u₁, hΛ, fun w => ?_⟩, ⟨hRH ▸ hχH, ΛH, SH, u₀H, u₁H, hΛH, fun w => ?_⟩,
        fun w => ?_⟩, rfl⟩
    · obtain ⟨ω, m, hωm, hcG⟩ := hw w
      exact ⟨ω, m, hωm, map_mul_inv_mul_eq dt₀ _ _ (cG₀ w) m (s₀ w) hcG⟩
    · obtain ⟨ω, m, hωm, hcH⟩ := hwH w
      exact ⟨ω, m, hωm, map_mul_inv_mul_eq dt₀ _ _ (cH₀ w) m (sH w) hcH⟩
    · exact map_mul_eq_map_mul_mul dt₀ (aG w) (aH w) (cc₀ w) (cG₀ w) (cH₀ w) (hrel w)
  have e1 := hA F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hdata γH γG
    { c' with
      aData := aData₀, chi := chi₀, weilChi := weilChi₀, sT := sT₀,
      rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
      dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } c'.aData hreg hc₀ hc₁
  have e2 := hX F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hdata γH γG
    { c' with
      chi := chi₀, weilChi := weilChi₀, sT := sT₀,
      rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
      dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } c'.chi c'.weilChi hreg hc₁ hc₂
  have e3 := hS F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hdata γH γG
    { c' with
      sT := sT₀, rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
      dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } c'.sT
    c'.rootDatum c'.base c'.rootDatumH c'.baseH c'.dualTorus c'.rootHom c'.rootHomH hreg hc₂ hc'
  exact heq.symm.trans (e1.trans (e2.trans e3))

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

/-- The reduction of the transport step of Langlands–Shelstad Theorem 3.7.A, for the data of
`TransferFactor.Weil.IsQuasiSplitTransferData`: the transported choices of `Weil.DeltaZeroAlongTransportStatement`
have the same `Δ_0`. -/
theorem deltaZeroTransportReduction : Weil.DeltaZeroTransportReductionStatement.{u} := by
  intro hC hI hIII2 hB hD hE F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair
    art jH s₀ sH v hdata γH γG c c' hreg hc hc'
  obtain ⟨v₃, hv₃⟩ := hc.deltaIIIOne
  obtain ⟨-, -, ⟨-, -, ⟨h, hh, -⟩, -⟩, -, -⟩ := id hv₃
  obtain ⟨-, -, ⟨-, -, ⟨h', hh', -⟩, -⟩, -, -⟩ := hc'.deltaIIIOne.choose_spec
  have hT := hC F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg hc
  have hT' := hC F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c' hreg hc'
  have hH := hB F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg hc
  have hH' := hB F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c' hreg hc'
  obtain ⟨φ, φsc, ψ, hφ⟩ := hD F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
    c c' hreg hc hc' hT hT' hH hH' h h' hh hh'
  obtain ⟨aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH, dualTorus, rootHom,
    rootHomH, hc'', hII, hIV, hIIII, hIIIT⟩ := hE F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH
      s₀ sH v hdata γH γG c c' hreg hc hc' hT hT' hH hH' h h' φ φsc ψ hφ
  refine ⟨aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH, dualTorus, rootHom,
    rootHomH, hc'', ?_⟩
  obtain ⟨v₁, hv₁⟩ := hc.deltaI
  obtain ⟨w, hw⟩ := hc.deltaIIITwo
  obtain ⟨v₁', v₃', hv₁', hv₃', hprod⟩ := hIIII v₁ v₃ hv₁ hv₃
  have e1 := hI F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg hc v₁ hv₁
  have e1' : deltaI F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) dsc aData sT = v₁' :=
    hI F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
      { c' with
        aData := aData, chi := chi, weilChi := weilChi, sT := sT,
        rootDatum := rootDatum, base := base, rootDatumH := rootDatumH, baseH := baseH,
        dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } hreg hc'' v₁' hv₁'
  have e3 : deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT = v₃ :=
    deltaIIIOneValueEq F K G (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT v₃
      hT hv₃
  have e3' : deltaIIIOne F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) γG c'.image sT =
      v₃' :=
    deltaIIIOneValueEq F K G (choiceWithTorus a₀ c'.inclusion c'.isMaximal) γG c'.image sT
      v₃' hT' hv₃'
  have e2 := hIII2 F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg hc w hw
  have e2' : deltaIIITwo D rootDatum base rootDatumH baseH
      (characterLattice.galoisRepresentation F K c'.torus)
      (cocharacterLattice.galoisRepresentation F K c'.torus) q (pair c'.torus)
      (Abelianization.of c'.image) weilChi dualTorus rootHom rootHomH s₀ sH = w :=
    hIII2 F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
      { c' with
        aData := aData, chi := chi, weilChi := weilChi, sT := sT,
        rootDatum := rootDatum, base := base, rootDatumH := rootDatumH, baseH := baseH,
        dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } hreg hc'' w (hIIIT w hw)
  have hp : ((v₁' : ℂˣ) : ℂ) * (v₃' : ℂ) = (v₁ : ℂ) * (v₃ : ℂ) := by
    rw [← Units.val_mul, ← Units.val_mul, hprod]
  simp only [deltaZero]
  simp only [QuasiSplitChoice.image] at e2 e3 e2' e3' ⊢
  rw [e1, e1', e2, e2', e3, e3', hII, hIV]
  linear_combination
    (deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point * (w : ℂ) *
      ((deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point ^ placePower F : ℝ) : ℂ)) * hp

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end
