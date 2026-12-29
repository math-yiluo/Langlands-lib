import Langlands.Endoscopy.TransferFactor.ChoiceSplitting
import Langlands.Endoscopy.TransferFactor.ChoiceChiEmbedding
import Langlands.Endoscopy.TransferFactor.DeltaIIITwoTransport
import Langlands.Endoscopy.TransferFactor.WeilCoherencePinnedProof
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTitsUnique
import Langlands.Endoscopy.Cover.PinnedDualGroupBraid
import Langlands.Endoscopy.LieKernel.OrdinaryChangeDetection

/-! # Transport of a pinned splitting and its Weyl corrections -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.Auxiliary

open Parameter Cover LocalDuality LieTrace.OrdinaryContext

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (d : GaloisPinningData F K G) {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "BTC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "pin" => d.toSplitPinning
local notation "rX" => characterLattice.galoisRepresentation F K T
local notation "rY" => cocharacterLattice.galoisRepresentation F K T

private local instance : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable {i : T.toGrp ⟶ G} {h : affinePoints G (CommAlgCat.of F K)}
  {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T} {I : Type u}

/-- Conjugation gives a root datum even after an arbitrary relabelling of the roots. -/
theorem rootDatum (he : IsConjugatingIso d i h e) (π : d.rootIndex ≃ I) :
    IsSplitPairingOf i (pairingTransport (pin).rootDatum π (characterLattice.congr e)
      (cocharacterLattice.congr e)) := by
  have hP := IsRootDatumOf.torusTransport e _ (ConjugatingIsoRoots.square d i h e he)
    (pin).isRootDatum
  refine ⟨hP.1, ?_, fun j => hP.2.2 (π.symm j)⟩
  rw [← hP.2.1]
  ext χ
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨π.symm k, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨π j, pairingTransport_root (pin).rootDatum π (characterLattice.congr e)
      (cocharacterLattice.congr e) j⟩

omit [IsSepClosure F K] in
/-- Index the pinning by the actual roots in the character lattice. -/
theorem index {R : Finset (splitCharacters F K T)}
    (hR : ∀ x, x ∈ R ↔ ∃ j, transportedRoot d e j = x) :
    ∃ π : d.rootIndex ≃ ↥R, ∀ j, (π j).val = transportedRoot d e j := by
  let f : d.rootIndex → ↥R := fun j => ⟨_, (hR _).mpr ⟨j, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun j k h => Splitting.transported_injective d e (congrArg Subtype.val h), ?_⟩
    intro k
    obtain ⟨j, hj⟩ := (hR k.val).mp k.property
    exact ⟨j, Subtype.ext hj⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

variable [IsAlgClosed K] [LocallyOfFiniteType G.X.hom]

omit [IsAlgClosed K] [LocallyOfFiniteType G.X.hom] in
/-- The cocharacter identity dual to the normalizer action on characters. -/
private theorem transpose (he : IsConjugatingIso d i h e) (σ : K ≃ₐ[F] K)
    (ω : (pin).rootDatum.weylGroup)
    (hw : ∀ χ : splitCharacters F K T, ω.val.weightEquiv
      (characterLattice.galoisRepresentation F K d.torus σ (e.hom ≫ χ)) = e.hom ≫ rX σ χ)
    (ν : cocharacterLattice (pin).torus) :
    cocharacterLattice.galoisRepresentation F K d.torus σ⁻¹ (ω.val.coweightEquiv ν) ≫ e.hom =
      rY σ⁻¹ (ν ≫ e.hom) := by
  have hP := IsRootDatumOf.torusTransport e _ (ConjugatingIsoRoots.square d i h e he)
    (pin).isRootDatum
  apply (LinearMap.IsPerfPair.bijective_right
    (torusTransportRootDatum e (pin).rootDatum).toLinearMap).injective
  refine LinearMap.ext fun χ => ?_
  rw [LinearMap.flip_apply, LinearMap.flip_apply, hP.1,
    latticePairing_galoisRepresentation_right F K T, inv_inv, ← Splitting.pairing_comp d,
    ← Splitting.pairing_comp d, ← hw]
  erw [RootPairing.Equiv.toLinearMap_weightEquiv]
  rw [d.isRootDatum.1, latticePairing_galoisRepresentation_right, inv_inv, (pin).isRootDatum.1]
  rfl

variable {W : Type u} [Group W] [TopologicalSpace W] {q : W →* (K ≃ₐ[F] K)}
  {n : ℕ} {grp : Subgroup (ComplexGL n × W)} {j : PinnedDualTorus d →* ComplexGL n}
  {x : d.rootIndex → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}

omit [TopologicalSpace W] in
/-- Transport both the pinned splitting and its representatives. For a given Weil element,
use the pinned Weyl element of the relative position of `h` and its translate. -/
private theorem twists (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (π : d.rootIndex ≃ I)
    (hs : IsLGroupSplitting grp d q j x s) (hl : DualTits.SimpleLifts grp (pin).base j x) :
    let P := pairingTransport (pin).rootDatum π (characterLattice.congr e) (cocharacterLattice.congr e)
    let b := baseTransport (pin).rootDatum π (characterLattice.congr e) (cocharacterLattice.congr e)
      (pin).base
    let k := dualEmbeddingTransport (cocharacterLattice.congr e) j
    IsDualSplitting grp P b k (x ∘ π.symm) s ∧
    ∀ w, ∃ ω m, IsGaloisWeylTwist grp P b rY q k (x ∘ π.symm) s w ω m ∧ (m, 1) ∈ grp := by
  have : Smooth G.X.hom := hG.smooth
  have : (pin).rootDatum.IsReduced := (pin).isReduced
  have hx (a : d.rootIndex) : (x ∘ π.symm) (π a) = x a := by simp
  refine ⟨IsDualSplitting.transport grp (pin).rootDatum π (characterLattice.congr e)
    (cocharacterLattice.congr e) (pin).base hx hs.2.1, fun w => ?_⟩
  obtain ⟨N, hN⟩ := canonicalTitsProduct K _ (pin)
  obtain ⟨ω,t,ht⟩ := Splitting.galois_coset d N he hN (q w)
  have hw := Splitting.relative_action d hi he he (q w) (N ω) t ht ω
    (titsWordComparison.1 K _ (pin) N hN ω)
  obtain ⟨ω', hω'⟩ := IsDualTitsElement.transport grp (pin).rootDatum π
    (characterLattice.congr e) (cocharacterLattice.congr e) (pin).base hx (DualTits.tits_spec hl ω)
  refine ⟨ω', DualTits.tits hl ω, ⟨hω', fun u => ?_⟩, DualTits.tits_mem hs.2.1.root_hom hl ω⟩
  let v := (dualCongr (cocharacterLattice.congr e)).symm u
  change _ * (s w * j v * (s w)⁻¹) * _ = j _
  rw [hs.2.2, DualTits.tits_conj hl]
  apply congrArg j
  apply MonoidHom.ext
  intro y
  apply congrArg u
  exact congrArg Multiplicative.ofAdd (transpose d he (q w) ω hw y.toAdd)

/-- Transport a single set of pinned data to a torus with a specified index type. -/
theorem side [Fintype I] (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (π : d.rootIndex ≃ I) (hq : Continuous q)
    (hs : IsLGroupSplitting grp d q j x s) (hl : DualTits.SimpleLifts grp (pin).base j x) :
    ∃ (P : SplitPairing F K T I) (b : P.Base) (z : I → Multiplicative ℂ →* ComplexGL n),
      IsSplitPairingOf i P ∧ IsGaloisRootPairing rX rY P ∧
      (∀ a, P.root (π a) = transportedRoot d e a ∧
        P.coroot (π a) = (pin).rootDatum.coroot a ≫ e.hom) ∧
      IsDualSplitting grp P b (dualEmbeddingTransport (cocharacterLattice.congr e) j) z s ∧
      ∀ ψ, IsWeilChiDatum q rX (pairingRootFinset P) ψ →
        ∃ c, IsChiEmbedding grp P b rX rY q ψ (dualEmbeddingTransport (cocharacterLattice.congr e) j)
          z s c ∧ ∀ w, (c w, w) ∈ grp := by
  have hP := rootDatum d he π
  obtain ⟨hb,hw⟩ := twists d hG hi he π hs hl
  refine ⟨_, _, _, hP, galois_pairing_of_maximal hG hi hP, ?_, hb, fun ψ hψ => ?_⟩
  · exact fun a => ⟨pairingTransport_root _ _ _ _ a, pairingTransport_coroot _ _ _ _ a⟩
  · exact embedding hG hi (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
      (E := K) T hi.1) hq hP hψ hb hw

end Langlands.Endoscopy.TransferFactor.Weil.Auxiliary
