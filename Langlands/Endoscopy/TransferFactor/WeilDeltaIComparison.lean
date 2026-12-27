import Langlands.Endoscopy.TransferFactor.ADataChangeTransport
import Langlands.Endoscopy.TransferFactor.CanonicalTitsProductProof
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof
import Langlands.Endoscopy.TransferFactor.PinnedNormalizerCosetsProof
import Langlands.Endoscopy.TransferFactor.ScRootPullbackProof
import Langlands.Endoscopy.TransferFactor.SimpleTitsComparisonProof
import Langlands.Endoscopy.TransferFactor.SplittingComparison
import Langlands.Endoscopy.TransferFactor.TitsWordComparisonProof
import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps

/-! # Comparison of values of the splitting factor -/

noncomputable section

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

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

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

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
  obtain ⟨f, hf, _⟩ := (torusDuality F K a.scTorus a.scPreimage_isTorus).1.2.2.2
  exact ((hf κ c v).mpr hp).symm.trans ((hf κ c v').mpr hp')

end

namespace Weil

set_option maxHeartbeats 800000 in
theorem deltaIChoiceValueEq : DeltaIChoiceValueEqStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH hdata γH γG c _ hc v hv
  let a := choiceWithTorus a₀ c.inclusion c.isMaximal
  exact IsDeltaIValue.unique_of_rootDatum a dsc c.rootDatum hdata.reductive hc.rootDatum
    (isDeltaIValue_deltaI F K a dsc c.aData c.sT ⟨v, hv⟩) hv

end Weil

end Langlands.Endoscopy.TransferFactor
