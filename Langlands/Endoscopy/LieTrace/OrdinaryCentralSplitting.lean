import Langlands.Endoscopy.LieTrace.OrdinaryRowVariation
import Langlands.Endoscopy.TransferFactor.WeilInnerTransport

/-! # Cancellation of common projected splitting cocycles -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel StableOrbit Weighted.GeometricLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {y y' : Space H} {x x' : Space G}
  {d : C.Diagram y x} {d' : C.Diagram y' x'}
  {f : Gal(K/F) → Points K G}

local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)
private abbrev SCoc (K : Type) [Field K] [Algebra F K] (a : AlgebraicFundamentalGroup.Choice F G) :=
  TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K))

namespace OrdinaryContext

/-- Splitting cocycles with given projection to the ambient group, using
root differentials on the chart and their pullbacks to the cover. -/
def SplitsOver (C : OrdinaryContext K G G H) (Z : RegularChart x) (f : Gal(K/F) → Points K G) : Prop :=
  let a := choiceWithTorus C.sc Z.i Z.maximal
  ∀ (A : splitCharacters F K Z.T → Kˣ),
    (∀ α ∈ rootFinset K Z.i, (A α : K) = (characterValue α (Z.geometricPoint K).val : DualNumber K).snd) →
    ∀ (B : splitCharacters F K a.scTorus → Kˣ),
      (∀ α ∈ rootFinset K Z.i, B (characterLattice.precompose ((CBC).map a.scToTorus) α) = A α) →
      ∃ s : SCoc K a, IsLocallyConstant s.val ∧ IsSplittingCocycle C.pinSC a.scInclusion B s ∧
        ∀ σ, coverPoints F K a (scTorusPoints F K a (s.val σ)) = f σ

/-- Copy a cocycle in the cover into a different preimage torus. The
common projection guarantees membership even when the two lifts differ. -/
private theorem copy_cocycle (s : SCoc K d.choice) (t : SCoc K d'.choice)
    (hs : IsLocallyConstant s.val) (ht : IsLocallyConstant t.val)
    (he : ∀ σ, coverPoints F K d.choice (scTorusPoints F K d.choice (s.val σ)) =
      coverPoints F K d'.choice (scTorusPoints F K d'.choice (t.val σ))) :
    ∃ (t' : SCoc K d'.choice) (ht' : IsLocallyConstant t'.val),
      (∀ σ, scTorusPoints F K d'.choice (t'.val σ) = scTorusPoints F K d.choice (s.val σ)) ∧
      torusH1Map F K d'.choice.scToTorus (lcClass t' ht') =
        torusH1Map F K d'.choice.scToTorus (lcClass t ht) := by
  have h (σ : Gal(K/F)) : ∃ u, scTorusPoints F K d'.choice u = scTorusPoints F K d.choice (s.val σ) :=
    exists_scTorusPoints_eq F K d'.choice _ _ ((he σ).trans (torusPoints_scToTorus d'.choice _).symm)
  choose u hu using h
  have hl : IsLocallyConstant u := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    refine ((IsLocallyConstant.iff_eventually_eq _).mp hs σ).mono fun τ hτ => ?_
    apply scTorusPoints_injective F K d'.choice
    rw [hu, hu, show s.val τ = s.val σ from hτ]
  let t' : SCoc K d'.choice := ⟨u, fun σ τ => by
    apply scTorusPoints_injective F K d'.choice
    rw [map_mul, scTorusPoints_smul, hu, hu, hu, s.property, map_mul, scTorusPoints_smul]⟩
  refine ⟨t', hl, hu, ?_⟩
  apply Subtype.ext
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  let p := affinePointsTarget _ (CommGroupScheme.groupHom d'.choice.scToTorus) (CommAlgCat.of F K)
  change p (u σ) = p (t.val σ)
  apply torusPoints_injective d'.choice
  unfold p
  rw [torusPoints_scToTorus, torusPoints_scToTorus, hu]
  exact he σ

variable [IsSepClosure F K] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem FactorChoice.value_over (c : FactorChoice d) (hG : IsConnectedReductive G)
    (hf : C.SplitsOver d.target.Z f) :
    ∃ (s : SCoc K d.choice) (hs : IsLocallyConstant s.val) (k : fixedDual (torusAction F K d.choice.scTorus)),
      (∀ σ, coverPoints F K d.choice (scTorusPoints F K d.choice (s.val σ)) = f σ) ∧
      k.val = scRestriction F K d.choice c.sT ∧ HasTorusValue F K d.choice.scTorus k (lcClass s hs) c.I := by
  obtain ⟨hd, ha, B, _, k, hB, -, hk, -⟩ := c.splitting
  obtain ⟨s, hs, hsc, he⟩ := hf c.aData c.values B hB
  obtain ⟨v, hv, -⟩ := existsUnique_hasTorusValue F K _ d.choice.scPreimage_isTorus k (lcClass s hs)
  let c' : FactorChoice d := ⟨c.aData, c.values, c.sT, c.transport, v,
    hd, ha, B, lcClass s hs, k, hB, ⟨s, hs, hsc, rfl⟩, hk, hv⟩
  refine ⟨s, hs, k, he, hk, ?_⟩
  rw [c.I_eq c' hG]
  exact hv

private theorem equal_values_of_projection [IsAlgClosed K]
    (hG : IsConnectedReductive G) (hC : C.CarriesRoots)
    (hc : ∀ σ, f σ ∈ Subgroup.center (Points K G))
    (hf : C.SplitsOver d.target.Z f) (hf' : C.SplitsOver d'.target.Z f)
    (c : FactorChoice d) (c' : FactorChoice d')
    {U : CommGroupScheme (Spec (CommRingCat.of F))}
    {l : d.choice.scTorus ⟶ U} {r : d'.choice.scTorus ⟶ U}
    (hU : IsInvariantQuotient F K d.choice.scInclusion d'.choice.scInclusion l r)
    (κ : fixedDual (torusAction F K U))
    (hl : ∀ k : fixedDual (torusAction F K d.choice.scTorus), k.val = scRestriction F K d.choice c.sT →
      IsDualPullback F K l k κ)
    (hr : ∀ k : fixedDual (torusAction F K d'.choice.scTorus), k.val = scRestriction F K d'.choice c'.sT →
      IsDualPullback F K r k κ) : c.I = c'.I := by
  obtain ⟨s, hs, k, he, hk, hv⟩ := c.value_over hG hf
  obtain ⟨t, ht, k', he', hk', hv'⟩ := c'.value_over hG hf'
  obtain ⟨t', ht', hu, hpt⟩ := copy_cocycle (d := d) (d' := d') s t hs ht
    (fun σ => (he σ).trans (he' σ).symm)
  have heq : torusH1Map F K l (lcClass s hs) = torusH1Map F K r (lcClass t' ht') := by
    apply Subtype.ext
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext σ
    have hz : scTorusPoints F K d.choice (s.val σ) ∈ Subgroup.center (Points K C.sc.cover) := by
      apply TransferFactor.Weil.Inner.central_of_coverPoints hG d.choice
      intro g
      rw [he]
      exact (Subgroup.mem_center_iff.mp (hc σ) g).symm
    have h := (hU.kernel (s.val σ)⁻¹ (t'.val σ)).mpr
      ⟨⟨_, hz⟩, (scTorusPoints F K d.choice).map_inv _, hu σ⟩
    rw [map_inv] at h
    exact (inv_mul_eq_one.mp h)
  obtain ⟨kpt, hkp⟩ := C.exists_adjustedPoint
  obtain ⟨v, hvr, -⟩ := hkp.existsUnique_realizesDual hC d'.target
  have hp : IsDualPullback F K d'.choice.scToTorus k' v := by
    intro ν
    rw [hk', ← c'.restriction_eq hkp hvr]
    rfl
  obtain ⟨w, hw, -⟩ := existsUnique_hasTorusValue F K _ d'.choice.scPreimage_isTorus k' (lcClass t' ht')
  have hw' : w = c'.I := by
    obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff _ d'.target.Z.maximal.1 v
    have h₁ := (hχ _ _).mp (hasTorusValue_torusH1Map d'.choice.scPreimage_isTorus d'.target.Z.maximal.1
      d'.choice.scToTorus hp hw)
    have h₂ := (hχ _ _).mp (hasTorusValue_torusH1Map d'.choice.scPreimage_isTorus d'.target.Z.maximal.1
      d'.choice.scToTorus hp hv')
    rw [hpt, h₂] at h₁
    exact h₁.symm
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff U hU.isTorus κ
  have h₁ := (hχ _ _).mp (hasTorusValue_torusH1Map d.choice.scPreimage_isTorus hU.isTorus l (hl k hk) hv)
  have h₂ := (hχ _ _).mp (hasTorusValue_torusH1Map d'.choice.scPreimage_isTorus hU.isTorus r (hr k' hk') hw)
  rw [heq, h₂, hw'] at h₁
  exact h₁.symm

theorem RelativeValue.one_of_splitsOver [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hC : C.CarriesRoots) (h₁ : d.lift = 1) (h₂ : d'.lift = 1) (hu : ∀ σ, C.u σ = 1)
    (hc : ∀ σ, f σ ∈ Subgroup.center (Points K G))
    (hf : C.SplitsOver d.target.Z f) (hf' : C.SplitsOver d'.target.Z f)
    {v : ℂ} (h : RelativeValue d d' v) : v = 1 := by
  obtain ⟨c, c', U, l, r, z, hz, κ, w, hU, ⟨a, b, hab⟩, hs, hw, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, hr, -⟩ := hs
  have hI := equal_values_of_projection hG hC hc hf hf' c c' hU κ
    (fun k hk ν => by rw [hk, hl]; rfl) (fun k hk ν => by rw [hk, hr]; rfl)
  have he : lcClass z hz = 1 := by
    apply Subtype.ext
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext σ
    obtain ⟨ha, hb, hσ⟩ := hab σ
    have ha' : a σ = 1 := by
      apply scTorusPoints_injective F K d.choice
      rw [ha, h₁, hu, smul_one, inv_one, one_mul, one_mul, map_one]
    have hb' : b σ = 1 := by
      apply scTorusPoints_injective F K d'.choice
      rw [hb, h₂, hu, smul_one, inv_one, one_mul, one_mul, map_one]
    change z.val σ = 1
    rw [hσ, ha', hb', map_one, map_one, inv_one, one_mul]
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff U hU.isTorus κ
  rw [hχ, he, map_one] at hw
  rw [hI, div_self', ← hw, one_mul, Units.val_one]

end OrdinaryContext

variable [IsSepClosure F K] [IsAlgClosed K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D : OrdinaryData G H}

/-- A single normalized pair suffices on any collection of direct images
whose splitting cocycles have the same central projection. -/
theorem OrdinaryGeometry.one_of_splitsOver (h : OrdinaryGeometry C D)
    (hC : C.CarriesRoots) (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1)
    (hc : ∀ σ, f σ ∈ Subgroup.center (Points K G))
    (A : C.ImageAt y x) (B : C.ImageAt y' x')
    (ha : C.SplitsOver A.Z f) (hb : C.SplitsOver B.Z f) (hn : D.Δ y' x' = 1) :
    D.Δ y x = 1 := by
  have hG : IsConnectedReductive G := IsConnectedReductive.of_fieldExtension C.pinS.isConnectedReductive
  obtain ⟨_, _, hv⟩ := h.2.2 y x y' x' ((h.2.1 _ _).mpr ⟨A.diagram ht⟩)
    ((h.2.1 _ _).mpr ⟨B.diagram ht⟩)
  rw [hn, div_one] at hv
  exact (OrdinaryContext.RelativeValue.transport hG hC (A.diagram ht) (B.diagram ht) hv).one_of_splitsOver
    hG hC rfl rfl hu hc ha hb

end Langlands.Endoscopy.LieTrace
