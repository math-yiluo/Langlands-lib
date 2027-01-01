import Langlands.Endoscopy.CoTempered.MixedSourceOrientation
import Langlands.Endoscopy.Classification.CompositionRow
import Langlands.Representation.Aubert.Twisted.IndexTwoCosets
import Langlands.Representation.Aubert.Twisted.IndexTwoTransport
import Langlands.Representation.Character.CompositionFactorCharacter
import Langlands.Representation.CuspidalSupport.QuasicuspidalFiniteLengthProof
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Realization by the composition factors of an extended pair -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open Aubert.Twisted MeasureTheory HarmonicAnalysis
universe u v w i g r o a

namespace MixedSourceLevis
variable {L : LocalGroup.{g}} {U V : SmoothRep.{0,g,r} ℂ (connected L).X}

/-- Extend the diagonal action, exchanging the summands in the index-two case. -/
private theorem extend_pair (h : Oriented L U V) :
    ∃ ρ : Representation ℂ L.X (U × V),
      ρ.comp L.identity.toSubgroup.subtype = U.representation.prod V.representation := by
  let σ := U.representation.prod V.representation
  rcases h with hall | ⟨δ, e, he⟩
  · let j : L.X →* L.identity.toSubgroup :=
      { toFun := fun x => ⟨x, hall x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    exact ⟨σ.comp j, rfl⟩
  let T : (U × V) →ₗ[ℂ] U × V :=
    (e.symm.toLinearMap.comp (LinearMap.snd ℂ U V)).prod
      (e.toLinearMap.comp (LinearMap.fst ℂ U V))
  have ht : ∀ h z, T (σ h z) = σ (δ.conjugation h) (T z) := by
    rintro h ⟨u, v⟩
    apply Prod.ext
    · change e.symm (V.representation h v) = U.representation (δ.conjugation h) (e.symm v)
      apply e.injective
      erw [he, δ.conjugation_conjugation, e.apply_symm_apply, e.apply_symm_apply]
    · exact he h u
  have hsq : ∀ z, T (T z) = z := by
    rintro ⟨u, v⟩
    exact Prod.ext (e.symm_apply_apply u) (e.apply_symm_apply v)
  exact ⟨δ.extend σ T ht hsq, δ.extend_comp_subtype σ T ht hsq⟩

/-- The two open stabilizers have an open intersection. -/
private theorem pair_smooth (U V : SmoothRep.{0,g,r} ℂ (connected L).X) :
    IsSmooth (U.representation.prod V.representation) := by
  rintro ⟨u, v⟩
  obtain ⟨I, hi⟩ := U.isSmooth u
  obtain ⟨J, hj⟩ := V.isSmooth v
  refine ⟨I ⊓ J, ?_⟩
  rw [fixedVectors, Representation.mem_invariants] at hi hj ⊢
  intro h
  exact Prod.ext (hi ⟨h.val, h.property.1⟩) (hj ⟨h.val, h.property.2⟩)

set_option maxHeartbeats 1800000 in
/-- The extension has finite length and its character on the identity component
is the sum of the two characters with respect to the restricted measure. -/
private theorem pair_trace (hU : U.IsAdmissible) (hV : V.IsAdmissible)
    (lU : U.HasFiniteLength) (lV : V.HasFiniteLength) (h : Oriented L U V) :
    ∃ (ρ : Representation ℂ L.X (U × V)) (ha : IsAdmissible ρ),
      (SmoothRep.of ρ ha.1).HasFiniteLength ∧
      ∀ f : SchwartzBruhat L.X, (∀ x, x ∉ L.identity → f x = 0) →
        Character.distribution L.haar ρ ha f =
          Character.distribution (connected L).haar U.representation hU (restrict L f) +
          Character.distribution (connected L).haar V.representation hV (restrict L f) := by
  obtain ⟨ρ, hρ⟩ := extend_pair h
  let R := SmoothRep.of (U.representation.prod V.representation) (pair_smooth U V)
  let i : U.representation.IntertwiningMap R.representation :=
    { toLinearMap := LinearMap.inl ℂ U V
      isIntertwining' := fun x => LinearMap.ext fun u => by
        change (U.representation x u, (0 : V)) = (U.representation x u, V.representation x 0)
        rw [map_zero] }
  let p : R.representation.IntertwiningMap V.representation :=
    { toLinearMap := LinearMap.snd ℂ U V
      isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  have he : SmoothRep.IsShortExact i p := by
    refine ⟨fun _ _ h => congrArg Prod.fst h, fun v => ⟨(0, v), rfl⟩, ?_⟩
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      rfl
    · intro hz
      exact ⟨z.1, Prod.ext rfl (show z.2 = 0 from hz).symm⟩
  have hR : R.IsAdmissible := by
    refine (isAdmissible_iff_of_shortExact ?_ i p he.1 he.2.1 he.2.2 R.isSmooth).mpr ⟨hU, hV⟩
    intro I
    obtain ⟨J, hJI, hc, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance (connected L).X ∅ I
    exact ⟨J, hc, hJI⟩
  have lR : R.HasFiniteLength := by
    let i' := Representation.IntertwiningMap.equivLinearMapAsModule _ _ i
    let p' := Representation.IntertwiningMap.equivLinearMapAsModule _ _ p
    have hex : LinearMap.range i' = LinearMap.ker p' := by
      ext v
      exact SetLike.ext_iff.mp he.2.2 v
    obtain ⟨hUN, hUA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp lU
    obtain ⟨hVN, hVA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp lV
    let := hUN
    let := hUA
    let := hVN
    let := hVA
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
      ⟨isNoetherian_of_range_eq_ker i' p' hex, isArtinian_of_range_eq_ker i' p' hex⟩
  have ha : IsAdmissible (ρ.comp L.identity.toSubgroup.subtype) := by rw [hρ]; exact hR
  let hfull := isAdmissible_of_comp_subtype L.identity.isOpen ρ ha
  refine ⟨ρ, hfull, ?_, ?_⟩
  · apply CuspidalSupport.QuasicuspidalFiniteLength.finiteLength_of_restriction ρ L.identity.toSubgroup
    rw [hρ]
    exact lR
  intro f hf
  let ν := (connected L).haar
  refine (@character_of_vanish_off L.X _ _ _ _ L.identity.toSubgroup L.identity.isOpen
    _ _ _ _ (connected L).lc (connected L).meas (connected L).borelSpace
    L.haar _ ν (connected L).isHaar rfl _ _ _ ρ hfull ha f hf).trans ?_
  have hc := @character_congr (connected L).X (connected L).grp (connected L).top
    (connected L).tg (connected L).meas (connected L).borelSpace (connected L).t2
    (connected L).lc (connected L).td ν (connected L).isHaar _ _ _ _ _ ha hR hρ
  have hd := Character.distribution_eq_add_of_isShortExact (G := (connected L).X)
    ν U R V hU hR hV i p he
  exact congrArg (fun D : Distribution (connected L).X => D (restrict L f)) (hc.trans hd)

set_option maxHeartbeats 1800000 in
/-- Half of the composition row realizes the average on every connected test. -/
private theorem pair_row {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,max g r,o} K) (x : Key K)
    (P Q : Ordinary.{g,max g r} (B.group x)) (π : B.S.Irr (B.P x).group)
    (lU : (induced P π).HasFiniteLength) (lV : (induced Q π).HasFiniteLength)
    (h : Oriented (B.group x) (induced P π) (induced Q π)) :
    ∃ v : B.S.Irr (B.P x).group →₀ ℂ, ∀ t : B.S.ConnectedTest (B.P x).group,
      B.S.realize _ v t.val =
        (P.term π (restrict (B.group x) t.val) + Q.term π (restrict (B.group x) t.val)) / 2 := by
  obtain ⟨ρ, ha, hf, ht⟩ := pair_trace.{g,max g r} (L := B.group x)
    (U := induced P π) (V := induced Q π) (P.indAdm π) (Q.indAdm π) lU lV h
  refine ⟨(2 : ℂ)⁻¹ • B.Y.compositionRow (B.P x).group ha hf, fun t => ?_⟩
  rw [map_smul, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  apply congrArg (· * (2 : ℂ)⁻¹)
  exact (B.Y.realize_compositionRow (B.P x).group ha hf t.val).trans (ht t.val t.property)

end MixedSourceLevis
open MixedSourceLevis

set_option maxHeartbeats 2100000 in
/-- Realize both principal orientations together for each standard label and input. -/
theorem mixedSourceOrientation : MixedSourceOrientationStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x Z e hl ho q hq π
  exact pair_row.{u,v,w,i,g,r,o} B x (Z.ordinaryChart e q) (Z.ordinaryChart e (mate x.G q))
      π (hl q hq π) (hl (mate x.G q) (mate_mem x.G hq) π) (ho q hq π)

end Langlands.Endoscopy.CoTempered
