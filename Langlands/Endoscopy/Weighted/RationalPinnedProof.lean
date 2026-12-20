import Langlands.Endoscopy.Weighted.RationalPinned
import Langlands.Endoscopy.Weighted.PinnedCellProof
import Langlands.Endoscopy.Weighted.PinnedRadicalProof
import Langlands.Endoscopy.Weighted.RationalKostantProof
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # Rational descent of the regular pinned orbit -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard Langlands.GroupScheme.Lie
open Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted
open scoped GeometricLie RationalLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 60000

namespace RationalPinned
open PinnedOrbit

local instance gaAffine {k : Type u} [Field k] : IsAffineHom (Ga k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

section Split

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
    (r : KostantRootMaps p c)

/-- Bracketing with the pinned vector accounts for the scaling on the positive map. -/
theorem negative_bracket (a : p.base.support) :
    ⁅p.pinning.rootVector a, targetMapLinear (r.neg a) k (gaEpsilon k)⁆ =
      (c a : k) • corootH p a := by
  have := p.isConnectedReductive.smooth
  rw [← r.tangent a, smul_lie, LinkedRoots.bracket_eq (r.relation a)]
  rfl

/-- The normalized bracket determines the vector on the opposite root line. -/
theorem negative_unique (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hc : ∀ a, IsUnit (c a : k)) (a : p.base.support) {y : Additive (lieKernel G k)}
    (hy : y ∈ weightSpace p.inclusion (-p.rootDatum.root a))
    (he : ⁅p.pinning.rootVector a, y⁆ = (c a : k) • corootH p a) :
    y = targetMapLinear (r.neg a) k (gaEpsilon k) := by
  have hn : corootH p a ≠ 0 := by
    intro h
    have hb := coroot_bracket a (p.pinning.rootVector_mem a)
    rw [h, zero_lie] at hb
    apply p.pinning.rootVector_ne_zero a
    rw [← inv_smul_smul₀ (two_ne_zero hw a) (p.pinning.rootVector a), ← hb, smul_zero]
  have hb : ⁅p.pinning.rootVector a, y⁆ ≠ 0 := he.symm ▸ smul_ne_zero (hc a).ne_zero hn
  have hy0 : y ≠ 0 := fun h => hb (by rw [h, lie_zero])
  let W := weightSpace p.inclusion (-p.rootDatum.root a)
  have hdim : Module.finrank k W = 1 := by
    let := p.rootDatum.indexNeg
    have hneg : p.rootDatum.root (-a.val) = -p.rootDatum.root a := by simp
    unfold W
    rw [← hneg]
    exact finrank_pinnedRootWeightSpace p (-a.val)
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨y, hy⟩ : W)
    (fun h => hy0 (congrArg Subtype.val h))).mp hdim
      ⟨_, LinkedRoots.tangent_mem (r.neg_weight a)⟩
  have hs' : s • y = targetMapLinear (r.neg a) k (gaEpsilon k) := congrArg Subtype.val hs
  have hs1 : s = 1 := by
    apply smul_left_injective k hb
    dsimp only
    rw [← lie_smul, hs', negative_bracket, one_smul, he]
  rwa [hs1, one_smul] at hs'

/-- For fixed scales the lowering sum is independent of the linked root maps. -/
theorem lowering_eq (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hc : ∀ a, IsUnit (c a : k)) (r' : KostantRootMaps p c) : r'.lowering = r.lowering := by
  unfold KostantRootMaps.lowering
  refine Finset.sum_congr rfl fun a _ => negative_unique r hw hc a ?_ (negative_bracket r' a)
  exact LinkedRoots.tangent_mem (r'.neg_weight a)

end Split

variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {P : GaloisPinningData F (SeparableClosure F) M}

local notation "K" => SeparableClosure F
local notation "MK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) M
local notation "pin" => GaloisPinningData.toSplitPinning P

local instance affineChange : IsAffineHom (MK).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

section Transport

/-- Coefficient transport sends the opposite line to the opposite line at the image root. -/
private theorem negative_weight (σ : Gal(K/F)) (a b : (pin).base.support)
    (hab : (P.galoisAction σ).indexEquiv a.val = b.val) {y : Additive (lieKernel MK K)}
    (hy : y ∈ weightSpace (pin).inclusion (-(pin).rootDatum.root a)) :
    baseChangeGaloisEquiv F K M σ y ∈ weightSpace (pin).inclusion (-(pin).rootDatum.root b) := by
  let χ := -(pin).rootDatum.root a
  have hx : y ∈ RelativeRoot.actionWeightSpace
      ((AutomorphicAction.conjugation P.inclusion).baseChange (algebraBaseMap F K)) χ := by
    rw [AutomorphicAction.baseChange_conjugation, RelativeRoot.actionWeightSpace_conjugation]
    exact hy
  have ht := RelativeRoot.galois_mem_actionWeightSpace F K
    (AutomorphicAction.conjugation P.inclusion) σ χ hx
  rw [AutomorphicAction.baseChange_conjugation, RelativeRoot.actionWeightSpace_conjugation] at ht
  have he : (P.galoisAction σ).weightMap χ = -(pin).rootDatum.root b := by
    unfold χ
    rw [map_neg, ← hab]
    exact congrArg Neg.neg ((P.galoisAction σ).root_weightMap_apply (pin).rootDatum (pin).rootDatum a)
  rw [← he]
  exact ht

variable [IsAffineHom P.torus.toGrp.X.hom]

/-- Equality of all character differentials identifies the transported coroot vector. -/
private theorem coroot_transport (σ : Gal(K/F)) (a b : (pin).base.support)
    (hab : (P.galoisAction σ).indexEquiv a.val = b.val) :
    baseChangeGaloisEquiv F K M σ (corootH pin a) = corootH pin b := by
  rw [corootH_eq, corootH_eq, KostantGalois.toralVector_tangent]
  apply congrArg (toralVector pin)
  obtain ⟨e, he, -⟩ := toralTangent K (pin).torus (pin).isSplitTorus
  apply (e K).injective
  apply toralAlgHom_ext K
  intro χ
  obtain ⟨ψ, rfl⟩ := (P.galoisAction σ).weightEquiv.surjective χ
  have hpair : latticePairing (pin).torus ((P.galoisAction σ).weightEquiv ψ)
      ((pin).rootDatum.coroot b) = latticePairing (pin).torus ψ ((pin).rootDatum.coroot a) := by
    rw [← hab, ← (pin).isRootDatum.1]
    exact P.pairing_weightEquiv_coroot _ _ _
  rw [he K, (he K _).cocharacter, hpair]
  have ht := KostantGalois.tangent_character σ P.torus (cocharacterTangent ((pin).rootDatum.coroot a)) ψ
  rw [characterValue_cocharacterTangent_snd, map_intCast] at ht
  exact ht

/-- Pinning preservation and invariant coefficients fix the full lowering sum. -/
theorem lowering_fixed (σ : Gal(K/F)) {c : (pin).base.support → ℤ} (r : KostantRootMaps pin c)
    (hp : KostantGalois.PreservesPinning σ P) (hw : IsUnit (Nat.card P.rootDatum.weylGroup : K))
    (hi : Invariant P c) (hc : ∀ a, IsUnit (c a : K)) :
    baseChangeGaloisEquiv F K M σ r.lowering = r.lowering := by
  let e := (P.galoisAction σ).indexEquiv.subtypeEquiv (fun i => hp.based i)
  let f := baseChangeGaloisEquiv F K M σ
  unfold KostantRootMaps.lowering
  refine (map_sum f.toAddEquiv _ _).trans (Fintype.sum_equiv e _ _ ?_)
  intro a
  refine negative_unique r hw hc (e a) (negative_weight σ a (e a) rfl
    (LinkedRoots.tangent_mem (r.neg_weight a))) ?_
  have he := hp.simple a
  change f ((pin).pinning.rootVector a) = (pin).pinning.rootVector (e a) at he
  have ht : f ((c a : K) • corootH pin a) = (c (e a) : K) • corootH pin (e a) := by
    rw [f.map_smulₛₗ, hi σ a (e a) rfl]
    change σ (c (e a) : K) • _ = _
    rw [map_intCast, show f (corootH pin a) = _ from coroot_transport σ a (e a) rfl]
  rw [← he]
  exact (baseChangeGaloisEquiv_lie F K σ M _ _).symm.trans
    ((congrArg f (negative_bracket r a)).trans ht)

end Transport

open RationalKostant

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum} {S : Set D.I}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    [IsAffineHom P.torus.toGrp.X.hom] {L : LeviCoordinates P.toSplitPinning D S}
    {c : P.toSplitPinning.base.support → ℤ} {b : RegularParameter π ρ S}
    {X : ToralPoint D (SeparableClosure F)} {z : RegularCartan P.toSplitPinning}

local notation "eL" => Lie.kernelBaseChangeLinearEquiv F K M K

/-- Descent of the cell at a single lift of a regular parameter. -/
private theorem descend_cell (h : Compatible π ρ P L) (hw : IsUnit (Nat.card P.rootDatum.weylGroup : K))
    (hc : ∀ a, IsUnit (c a : K)) (r : KostantRootMaps pin c)
    (hf : ∀ σ : Gal(K/F), baseChangeGaloisEquiv F K M σ r.lowering = r.lowering)
    (hX : toralOrbit S X = b.val) (hz : z.x = L.coordinates X) :
    ∃ y : RationalLie.Space M, InPinnedCell pin r.lowering z.vector
      ((eL).symm (GeometricLie.extend K M y).val) := by
  obtain ⟨C, hG, hL⟩ := chart h hX hz
  have hs (σ : Gal(K/F)) : ∃ z' : RegularCartan pin,
      C.lie (σ • C.lie.symm (z.vector + r.lowering)) = z'.vector + r.lowering ∧
      ∃ w, z'.x = z.x.comp (toralAction K (pin).rootDatum w) := by
    obtain ⟨z', he, -, hz'⟩ := stable h hX hz σ
    refine ⟨z', ?_, ?_⟩
    · rw [hL]
      change baseChangeGaloisEquiv F K M σ (z.vector + r.lowering) = _
      rw [map_add, he, hf]
    · obtain ⟨w, hw'⟩ := (L.orbit_iff _ _).mp ((b.property.2 σ X hX).trans hX.symm)
      exact ⟨w, by rw [hz', hz]; exact hw'.symm⟩
  obtain ⟨y, hy⟩ := PinnedRadicalProof.pinnedRadicalStatement.descend C r pinnedCell
    h.pinned hw hc hG hs
  unfold KostantChart.cell at hy
  rw [hL] at hy
  exact ⟨y, hy⟩

/-- One descended point gives the required chart and conjugator at every lift. -/
private theorem common (h : Compatible π ρ P L) (hw : IsUnit (Nat.card P.rootDatum.weylGroup : K))
    (hc : ∀ a, IsUnit (c a : K)) (r : KostantRootMaps pin c)
    (hX : toralOrbit S X = b.val) (hz : z.x = L.coordinates X) {y : RationalLie.Space M}
    (hy : InPinnedCell pin r.lowering z.vector ((eL).symm (GeometricLie.extend K M y).val))
    (X' : ToralPoint D K) (hX' : toralOrbit S X' = b.val) : RationalPinned.Represents π ρ P L r y X' := by
  have hu := unit_of_orbit L hX'
  obtain ⟨z', hz'⟩ := cartan_of_unit (p := pin) _ hu
  rw [← hz'] at hu
  obtain ⟨C, hG, hL⟩ := chart h hX' hz'
  obtain ⟨w, hw'⟩ := (L.orbit_iff X' X).mp (hX'.trans hX.symm)
  have hy' := (pinnedCell.translate hw hc r z z' ⟨w, by rw [hz', hz, hw']⟩).mp hy
  refine ⟨z', hz', hu, C, hG, hL, ?_, ?_, ?_⟩
  · unfold KostantChart.cell
    rw [hL]
    exact hy'
  · intro σ
    obtain ⟨z'', he, -, hx⟩ := stable h hX' hz' σ
    rw [hL]
    exact ⟨z'', he, hx⟩
  · obtain ⟨g, hg, -⟩ := pinnedCell.transport hw hc r z' hy'
    rw [hL]
    exact transporter (z := z') (y := y) hg.1

end RationalPinned

/-- The regular pinned orbit has a rational representative common to all toral lifts,
unique up to rational conjugacy. -/
theorem rationalPinned {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F (SeparableClosure F) M)
    [IsAffineHom P.torus.toGrp.X.hom] (L : LeviCoordinates P.toSplitPinning D S) :
    RationalPinnedStatement π ρ S M P L := by
  intro h hw c hi hc
  refine ⟨(pinnedCell _ _ P.toSplitPinning hw c hc).1, ?_⟩
  intro r
  have hf := fun σ => RationalPinned.lowering_fixed σ r (h.pinned σ) hw hi hc
  refine ⟨RationalPinned.lowering_eq r hw hc, hf, ?_⟩
  intro b
  obtain ⟨X, hX, hr⟩ := b.property.1
  obtain ⟨z, hz⟩ := RationalKostant.cartan_of_unit (p := P.toSplitPinning) _ (L.unit_discriminant hr)
  obtain ⟨y, hy⟩ := RationalPinned.descend_cell h hw hc r hf hX hz
  have hall := RationalPinned.common h hw hc r hX hz hy
  refine ⟨y, hall, ?_⟩
  intro y' hy'
  exact RationalPinned.move π ρ P L r pinnedCell hw hc r rfl rfl (hall X hX) (hy' X hX)

end Langlands.Endoscopy.Weighted
