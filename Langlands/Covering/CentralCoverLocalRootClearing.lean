import Langlands.Analysis.Meromorphic.CoordinateRootClearing
import Langlands.Analysis.Meromorphic.LineJetDivision
import Langlands.Covering.CentralCoverAutomorphicCuspidalVanishing
import Langlands.Covering.CentralCoverAutomorphicLineJets
import Langlands.Covering.CentralCoverCuspidalTestEvaluation
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Metric Set
open scoped CategoryTheory.MonObj Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts fam π σ) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {K : Subgroup (AdelicGroupPoints F G)} (R : ℝ) (L : Subgroup E)
  {X κ : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ}

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.affineU StandardParabolicFamily.closedU StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "qL[" J "]" => (fam.l J ≫ fam.p J)
local notation "iL[" J "]" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F (fam.M J) G qL[J])
local notation "EL[" J "]" => CoverPullback π iL[J]
local notation "πL[" J "]" => coverPullbackProjection π iL[J]
local notation "σL[" J "]" => coverPullbackRationalLift qL[J] hσ
local notation "test[" J "]" => coverLeviTestPairing fam J hπ hσ
local notation "V[" R "," L "]" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "val[" R "," L "]" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
local notation "𝔉" => V[R,L]
local notation "value" => val[R,L]
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "Auto" => IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range Kinf rho
local notation "Test[" J "]" H => IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
  (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
  πL[J] (σL[J]).range H (rho.restrict qL[J])

/-- A root product clearing all cuspidal tests of a local uniform-growth presentation
clears all its scalar evaluations on one neighborhood. -/
def CoverLocalRootClearingStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  IsMaximalCompactSubgroup F G K → (∀ J : Idx, IsIwasawaCompact (fam.p J) K) →
  IsFiniteLevelSubgroup π L →
  ∀ (roots : Set κ) (rootForm : κ → X →ₗ[ℂ] ℂ) (EP : X → E → ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ)
    (W : TopologicalSpace.Opens (Fin n → ℂ)), s₀ ∈ W →
    ∀ (f : W → 𝔉) (D : Set W), IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D →
      (∀ t ∈ D, value (f t) = EP (e t) ∧ Auto (value (f t))) →
      (∃ (S : Finset κ) (m : ℕ) (T : Set (Fin n → ℂ)), (S : Set κ) ⊆ roots ∧
          IsOpen T ∧ s₀ ∈ T ∧ ∀ (J : Idx) (H : Subgroup (InfiniteAdelicGroupPoints F (fam.M J))),
          CompactIwasawa.IsMaximalCompact H → ∀ ψ : EL[J] → ℂ,
          (Test[J] H) ψ → IsCoverCuspidal πL[J] σL[J] ψ → ∀ g : E,
          ∃ b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ b T ∧ ∀ t ∈ D, (t : Fin n → ℂ) ∈ T →
            b t = (∏ β ∈ S, rootForm β (e t - e s₀)) ^ m * test[J] ψ (j.constantTerm J (value (f t))) g) →
      HasLocalRootClearing roots rootForm EP e s₀

set_option maxHeartbeats 5000000 in
theorem coverLocalRootClearing :
    CoverLocalRootClearingStatement (K := K) (X := X) (κ := κ) (n := n) j hπ hσ rho hN hrho hsmooth hcalc R L := by
  intro hKmax hK hL roots rootForm EP e s₀ W hs₀ f D hf hregular hclear
  classical
  obtain ⟨S, m, T, hS, hTo, hsT, htests⟩ := hclear
  let p (s : Fin n → ℂ) := (∏ β ∈ S, rootForm β (e s - e s₀)) ^ m
  have hp : Differentiable ℂ p := differentiable_centeredLinearProduct rootForm e s₀ S m
  obtain ⟨U', hU'o, hU'c, hsU', den, num, hden, hdenne, hnum, heq⟩ := hf.2.2.2 ⟨s₀, hs₀⟩
  let U := Subtype.val '' U'
  let D₀ := Subtype.val '' D
  have hUo : IsOpen U := W.isOpen.isOpenMap_subtype_val _ hU'o
  have hUc : IsPreconnected U := hU'c.isPreconnected.image _ continuous_subtype_val.continuousOn
  have hsU : s₀ ∈ U := ⟨⟨s₀, hs₀⟩, hsU', rfl⟩
  have hD₀ : IsOpen D₀ := W.isOpen.isOpenMap_subtype_val _ hf.1
  have hWD₀ : (W : Set (Fin n → ℂ)) ⊆ closure D₀ := fun t ht =>
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨t, ht⟩, hf.2.1 _, rfl⟩
  obtain ⟨r, hr, hrUT⟩ := Metric.isOpen_iff.mp (hUo.inter hTo) s₀ ⟨hsU, hsT⟩
  let B := ball s₀ r
  have hBo : IsOpen B := isOpen_ball
  have hBU : B ⊆ U := fun _ ht => (hrUT ht).1
  have hBT : B ⊆ T := fun _ ht => (hrUT ht).2
  have hsB : s₀ ∈ B := mem_ball_self hr
  have hBD : B ⊆ closure D₀ := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := hBU hs
    exact hWD₀ t.property
  have hBDne : (B ∩ D₀).Nonempty := _root_.mem_closure_iff.mp (hBD hsB) B hBo hsB
  let d₀ := extendOpens den
  let a₀ := extendOpens num
  have hd₀ : DifferentiableOn ℂ d₀ U := differentiableOn_extendOpens hU'o hden
  have hd₀ne : ∃ s ∈ U, d₀ s ≠ 0 := by
    obtain ⟨t, ht, hdt⟩ := hdenne
    exact ⟨t, ⟨t, ht, rfl⟩, by simpa only [d₀, extendOpens_coe] using hdt⟩
  have had (ell : 𝔉 →L[ℂ] ℂ) : DifferentiableOn ℂ (fun s => ell (a₀ s)) B := by
    refine ((differentiableOn_extendOpens hU'o (hnum ell)).mono hBU).congr (fun s _ => ?_)
    by_cases hs : s ∈ W <;> simp [a₀, extendOpens, hs]
  have hh (t : W) (htB : (t : Fin n → ℂ) ∈ B) (htD : t ∈ D) :
      d₀ t • f t = a₀ t := by
    obtain ⟨t', ht', he⟩ := hBU htB
    have htU' : t ∈ U' := Subtype.ext he ▸ ht'
    simpa only [d₀, a₀, extendOpens_coe] using heq t ⟨htD, htU'⟩
  have hAuto (s : Fin n → ℂ) (hs : s ∈ B ∩ D₀) : Auto (value (a₀ s)) := by
    obtain ⟨t, ht, rfl⟩ := hs.2
    rw [← hh t hs.1 ht, UniformGrowthFrechetSpace.toFun_smul]
    exact (coverAutomorphicFunctionsOn hπ rho hN hsmooth hcalc σ.range Kinf).smul_mem _ (hregular t ht).2
  let TestIndex := Σ J : Idx, Σ H : Subgroup (InfiniteAdelicGroupPoints F (fam.M J)),
    {ψ : EL[J] → ℂ // CompactIwasawa.IsMaximalCompact H ∧ (Test[J] H) ψ ∧ IsCoverCuspidal πL[J] σL[J] ψ} × E
  choose tests hTest using fun i : TestIndex => coverCuspidalTestEvaluation_anyExponent hπ hσ
    (j.isLift_representedRadicalLift i.1) rho hN hrho hsmooth hcalc R L i.2.1 i.2.2.1.2.1
    i.2.2.1.val i.2.2.1.2.2.1 i.2.2.1.2.2.2
  let obs (i : TestIndex) := tests i i.2.2.2
  have hObs (i : TestIndex) (v : 𝔉) :
      obs i v = test[i.1] i.2.2.1.val (j.constantTerm i.1 (value v)) i.2.2.2 := by
    have h := (hTest i i.2.2.2 v).2
    rwa [j.coverSubgroupConstantTerm_representedRadicalLift] at h
  have hDetect (v : 𝔉) (hv : Auto (value v)) (h : ∀ i, obs i v = 0) : v = 0 := by
    apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
    change value v = 0
    apply coverAutomorphicCuspidalVanishing hπ hσ fam j rho hN hsmooth hcalc K hKmax hK _ hv
    intro J H hH ψ hψ hCusp g
    let i : TestIndex := ⟨J, H, ⟨ψ, hH, hψ, hCusp⟩, g⟩
    exact (hObs i v).symm.trans (h i)
  let G₀ (s : Fin n → ℂ) (g : E) := value (a₀ s) g
  let T₀ (s : Fin n → ℂ) (i : TestIndex) := obs i (a₀ s)
  let ev := UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L
  have hGd (g : E) : DifferentiableOn ℂ (fun s => G₀ s g) B := had (ev g)
  have hTd (i : TestIndex) : DifferentiableOn ℂ (fun s => T₀ s i) B := had (obs i)
  have hJet (s : Fin n → ℂ) (hs : s ∈ B) (dir : Fin n → ℂ) (k : ℕ) (c : ℕ → ℂ)
      (hz : ∀ i, ∑ l ∈ Finset.range k, c l * lineJet T₀ s dir l i = 0) (g : E) :
      ∑ l ∈ Finset.range k, c l * lineJet G₀ s dir l g = 0 := by
    obtain ⟨w, hw, hwRead⟩ := coverAutomorphicLineJets σ hsmooth hcalc rho hN hrho R L Kinf
      hπ hL n a₀ B D₀ hBo (convex_ball s₀ r).isPreconnected hD₀ hBDne had hAuto s hs dir k c
    have hwzero := hDetect w hw fun i => (hwRead (obs i)).trans (hz i)
    simpa only [hwzero, map_zero, lineJet, G₀, ev, UniformGrowthFrechetSpace.evalCLM_apply] using (hwRead (ev g)).symm
  have hCt (i : TestIndex) : ∃ b, DifferentiableOn ℂ b B ∧
      ∀ s ∈ B, p s * T₀ s i = d₀ s * b s := by
    obtain ⟨b, hb, hbeq⟩ := htests i.1 i.2.1 i.2.2.1.2.1 i.2.2.1.val
      i.2.2.1.2.2.1 i.2.2.1.2.2.2 i.2.2.2
    have hb' := hb.mono hBT
    refine ⟨b, hb', EqOn.of_subset_closure (s := B ∩ D₀) ?_ (hp.differentiableOn.mul (hTd i)).continuousOn
      ((hd₀.mono hBU).mul hb').continuousOn inter_subset_left (fun s hs => hBo.inter_closure ⟨hs, hBD hs⟩)⟩
    rintro s ⟨hs, t, ht, rfl⟩
    change p t * obs i (a₀ t) = d₀ t * b t
    rw [← hh t hs ht, map_smul, smul_eq_mul, hbeq t ht (hBT hs), ← hObs i]
    ring
  have hdFreq : ∃ᶠ s in 𝓝 s₀, d₀ s ≠ 0 := by
    change ¬ ∀ᶠ s in 𝓝 s₀, ¬ d₀ s ≠ 0
    simp only [not_not]
    intro hz
    obtain ⟨O, hO, hOo, hsO⟩ := _root_.mem_nhds_iff.mp (inter_mem (hUo.mem_nhds hsU) hz)
    obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_differentiableOn hUo hUc hd₀ hd₀ne hOo
      (fun t ht => (hO ht).1) ⟨s₀, hsO⟩
    exact hne (hO hs).2
  obtain ⟨V, hV, H, hHd, hHeq, -⟩ := exists_lineJet_division hBo hsB hGd hTd hp.differentiableOn
    (hd₀.mono hBU) hdFreq hJet hCt
  obtain ⟨O, hO, hOo, hsO⟩ := _root_.mem_nhds_iff.mp (inter_mem hV (hBo.mem_nhds hsB))
  let Dnz := D₀ ∩ {s | d₀ s ≠ 0}
  refine ⟨Dnz, O, hOo, hsO, ?_, S, m, hS, fun g => ⟨fun s => H s g, (hHd g).mono
    (fun s hs => (hO hs).1), ?_⟩⟩
  · intro s hs
    apply _root_.mem_closure_iff.mpr
    intro A hAo hsA
    obtain ⟨t, htA, htD⟩ := _root_.mem_closure_iff.mp (hBD (hO hs).2) (A ∩ B) (hAo.inter hBo) ⟨hsA, (hO hs).2⟩
    obtain ⟨x, ⟨⟨hxA, hxB⟩, hxD⟩, hxnz⟩ := exists_ne_zero_of_differentiableOn hUo hUc hd₀ hd₀ne
      ((hAo.inter hBo).inter hD₀) (fun t ht => hBU ht.1.2) ⟨t, htA, htD⟩
    exact ⟨x, hxA, hxD, hxnz⟩
  · rintro s ⟨hs, ⟨t, ht, rfl⟩, hnz⟩
    apply mul_left_cancel₀ hnz
    change d₀ t * H t g = d₀ t * (p t * EP (e t) g)
    have he := congrArg (fun v => ev g v) (hh t (hO hs).2 ht)
    change ev g (d₀ t • f t) = G₀ t g at he
    rw [map_smul, smul_eq_mul, UniformGrowthFrechetSpace.evalCLM_apply, (hregular t ht).1] at he
    rw [hHeq t (hO hs).1 g, ← he]
    ring

end Langlands.Covering.CentralCover
