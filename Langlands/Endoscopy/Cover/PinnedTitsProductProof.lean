import Langlands.Endoscopy.Cover.PinnedTitsProduct
import Langlands.Endoscopy.Cover.TitsSystem
import Langlands.Endoscopy.TransferFactor.DualTitsTwist
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots
import Langlands.GroupScheme.SubgroupBaseChange

/-!
# The Tits product for a maximal torus inside a pinned matrix L-group

This module proves `PinnedTitsProductStatement`. The Galois group `Gal(K/F)` acts on the split
root pairing `P` through `IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus`, so a pinned
realization is an instance of `TransferFactor.DualTits.TwistData`, and the statement follows from
the general results there; the remaining work identifies the roots `P.root β` with the indices of
`CoverDatum.ofRoots`, the positivity of a base with a base gauge, and the Galois action on root
indices with the action of the cover datum.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic TransferFactor.DualTits Langlands.Group.RootBase

universe u v w

section Roots

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} {I : Type v} {P : SplitPairing F K T I}

/-- The roots of a split pairing of `i` are the roots of `T_K` in `G_K`. -/
theorem IsSplitPairingOf.range_root (hP : IsSplitPairingOf i P) :
    Set.range P.root = rootSet K i :=
  hP.2.1

theorem IsSplitPairingOf.rootSet_finite [Finite I] (hP : IsSplitPairingOf i P) :
    (rootSet K i).Finite := by
  rw [← hP.range_root]
  exact Set.finite_range _

theorem IsSplitPairingOf.root_mem [Finite I] (hP : IsSplitPairingOf i P) (β : I) :
    P.root β ∈ rootFinset K i :=
  (mem_rootFinset hP.rootSet_finite).mpr (hP.range_root ▸ Set.mem_range_self β)

/-- The root `P.root β` as an index of the cover datum of the roots. -/
def IsSplitPairingOf.rootIndex [Finite I] (hP : IsSplitPairingOf i P) (β : I) :
    ↥(rootFinset K i) :=
  ⟨P.root β, hP.root_mem β⟩

/-- The indices of `P` are in bijection with the roots of `T_K` in `G_K`. -/
theorem IsSplitPairingOf.rootIndex_bijective [Finite I] (hP : IsSplitPairingOf i P) :
    Function.Bijective hP.rootIndex := by
  refine ⟨fun β γ h => P.root.injective (congrArg Subtype.val h), fun a => ?_⟩
  obtain ⟨β, hβ⟩ : a.val ∈ Set.range P.root := by
    rw [hP.range_root]
    exact (mem_rootFinset hP.rootSet_finite).mp a.property
  exact ⟨β, Subtype.ext hβ⟩

/-- The gauge `basePositive` of a base is positivity for the base. -/
theorem basePositive_root_iff [Finite I] [P.IsReduced] (b : P.Base) (β : I) :
    basePositive P b (P.root β) ↔ b.IsPos β := by
  have : Module.IsReflexive ℤ
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :=
    .of_isPerfPair P.toLinearMap.flip
  have : Module.IsReflexive ℤ (splitCharacters F K T) := .of_isPerfPair P.toLinearMap
  rw [isPos_iff_coroot_mem_closure b β]
  constructor
  · rintro ⟨γ, hγ, hc⟩
    rwa [P.root.injective hγ] at hc
  · exact fun h => ⟨β, rfl, h⟩

variable [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
  (hcl : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left)
  (hP : IsSplitPairingOf i P)

/-- The Galois action on the cover datum of the roots is the Galois action on root indices. -/
theorem ofRoots_act_rootIndex [Finite I] (σ : K ≃ₐ[F] K) (β : I) :
    (CoverDatum.ofRoots hG hi hT).act σ (hP.rootIndex β) =
      hP.rootIndex ((IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP σ
        ).indexEquiv β) := by
  apply Subtype.ext
  change characterLattice.galoisRepresentation F K T σ (P.root β) = P.root _
  exact RootPairing.Hom.root_weightMap_apply P P β
    (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP σ).toHom

/-- The multiplication defect of LS 2.1.A, written over the indices of `P`, is the value of the
Tits cocycle of the cover datum of the roots at a base gauge. -/
theorem titsValue_ofRoots [Fintype I] [P.IsReduced] (b : P.Base)
    (p : (CoverDatum.ofRoots hG hi hT).Gauge) (hp : IsBaseGauge (CoverDatum.ofRoots hG hi hT) P b p)
    (σ τ : K ≃ₐ[F] K) :
    (∏ β ∈ Finset.univ.filter (fun β => b.IsPos β ∧
        ¬ b.IsPos ((IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP
          σ⁻¹).indexEquiv β) ∧
        b.IsPos ((IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP
          (σ * τ)⁻¹).indexEquiv β)),
        tensorPoint P.toLinearMap (-1) (P.root β)) =
      (CoverDatum.ofRoots hG hi hT).titsValue p (σ, τ) := by
  have hpos : ∀ β, hP.rootIndex β ∈ p.pos ↔ b.IsPos β := fun β =>
    (hp _).trans (basePositive_root_iff b β)
  unfold CoverDatum.titsValue
  refine Finset.prod_bijective hP.rootIndex hP.rootIndex_bijective (fun β => ?_) (fun β _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      Set.mem_univ, ofRoots_act_rootIndex hG hi hT hcl hP, hpos]
  · change _ = tensorPoint (latticePairing _) (-1) (P.root β)
    rw [hP.1]

end Roots

/-- **The pinned Tits product** (Langlands–Shelstad 2.1.A and §2.6; Kaletha (4.1.1)). -/
theorem pinnedTitsProduct : PinnedTitsProductStatement := by
  intro F K _ _ _ _ _ _ G _ _ T i hG hi hT I _ P _ hP b W _ _ _ q _ L j x s hR
  have hcl : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left :=
    hi.2.1.baseChange (algebraBaseMap F K)
  have H : TwistData L.group P b (torusAction F K T)
      (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP) q.toMonoidHom j x s :=
    ⟨hR.splitting, ⟨hR.simple.1, hR.simple.2⟩, fun _ => rfl, hR.stable⟩
  refine ⟨existsUnique_isDualTitsElement H.lifts, H.existsUnique_isGaloisWeylTwist,
    fun a ha => ?_⟩
  obtain rfl : a = H.lift := funext fun w => (H.eq_of_isGaloisWeylTwist (ha w).choose_spec).2
  refine ⟨?_, H.lift_mem, fun p hp u v => ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro w₀
    refine ⟨{w | s w = s w₀} ∩ q ⁻¹' {q w₀},
      (hR.locallyConstant.isOpen_fiber _).inter ((isOpen_discrete _).preimage (map_continuous q)),
      ⟨rfl, rfl⟩, fun w hw => H.lift_eq_of hw.1 hw.2⟩
  · rw [H.lift_mul_lift, H.titsSign_eq]
    congr 2
    exact titsValue_ofRoots hG hi hT hcl hP b p hp (q u) (q v)

end Langlands.Endoscopy.Cover
