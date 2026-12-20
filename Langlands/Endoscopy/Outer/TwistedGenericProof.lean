import Langlands.Endoscopy.Outer.TwistedGenericStatement
import Langlands.Endoscopy.Outer.EvenWhittakerProof
import Langlands.Endoscopy.Outer.OddFactorsProof
import Langlands.Endoscopy.Outer.LocalTestProof
import Langlands.Endoscopy.Outer.CosetTraceProof
import Langlands.Endoscopy.Outer.RodierRestrictionProof
import Langlands.Endoscopy.Outer.RodierCoefficientProof
import Langlands.Endoscopy.Outer.PacketDetectionProof

/-! # A single matching tensor detecting the pinned reflection -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification Packet Tempered Whittaker

universe u v w i g r o a

variable {F : Type g} [NontriviallyNormedField F] {p q : ℕ} {d : Fˣ}
  {L H K : LocalGroup.{g}}

private theorem reflection [CharZero F] (M : Matrices p q d L H K) (ψ : AddChar F ℂ) :
    Preserves M.epsilon M.radical (M.character ψ) ∧ M.epsilon ^ 2 = 1 ∧
      M.epsilon ∉ L.identity := by
  have he : M.src M.epsilon = EvenOrthogonal.epsilon (p+q) d :=
    M.src.apply_symm_apply _
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨v, hv, hχ⟩ := (EvenOrthogonal.evenWhittaker.{g,g} F (p+q) d ψ).1
      ⟨M.src u.val, u.property⟩
    have hm : M.src.symm v.val ∈ M.radical := by
      change M.src (M.src.symm v.val) ∈ EvenOrthogonal.unipotent (p+q) d
      rw [M.src.apply_symm_apply]
      exact v.property
    refine ⟨⟨M.src.symm v.val, hm⟩, ?_, ?_⟩
    · apply M.src.injective
      rw [map_mul, map_mul, he, M.src.apply_symm_apply]
      exact hv
    · have hv' : M.src.toMonoidHom.subgroupComap (EvenOrthogonal.unipotent (p+q) d)
          ⟨M.src.symm v.val, hm⟩ = v := Subtype.ext (M.src.apply_symm_apply _)
      exact (congrArg (EvenOrthogonal.whittaker (p+q) d ψ) hv').trans hχ
  · apply M.src.injective
    rw [map_pow, he, EvenOrthogonal.epsilon_sq, map_one]
  · rw [M.src_component, he, EvenOrthogonal.notMem_special_iff, EvenOrthogonal.matrix_det,
      EvenOrthogonal.det_epsilon]
    rfl

private theorem single_indicator {J : Type o} (ι : H.X ≃* SplitBC.points .sp p F)
    (ψ : AddChar F ℂ) (σ : J → LocalGroup.Irr.{g,r} H)
    (h : ∃! j, symplecticGeneric (H := H) ι ψ (σ j)) :
    Single (fun j => indicator (H := H) ι ψ (σ j)) := by
  classical
  obtain ⟨j, hj, hu⟩ := h
  refine ⟨j, ite_eq_left hj, fun k hk => ite_eq_right ?_⟩
  exact fun hkg => hk (hu k hkg)

/-- Each representation has its own expansion neighborhood and lower coefficients. -/
private theorem family_expansion
    [MeasureTheory.Measure.IsMulRightInvariant L.haar]
    {M : Matrices p q d L H K} (P : M.Descent) {ψ : AddChar F ℂ}
    (h : Preserves M.epsilon M.radical (M.character ψ)) (hsq : M.epsilon ^ 2 = 1)
    (hjac : P.D.jacobian = ((‖(2 : F)‖ : ℂ) ^ (p+q))⁻¹)
    (hc : M.CompactApproximation.{g,r} P ψ) {J : Type o} (π : J → LocalGroup.Irr.{g,r} L)
    (ht : ∀ j, L.Tempered (π j))
    (hd : ∀ j, AtMostOne M.radical (M.character ψ) (L.model (π j)).representation) :
    P.D.Expands P.A.nil (evaluates (L := L) π)
      (fun j => ((‖(2 : F)‖ : ℂ) ^ (p+q))⁻¹ * whittakerTrace h (L.model (π j)).representation) := by
  obtain ⟨R, hR, hχ, hη, hfil, hexp⟩ := hc
  rw [← hjac]
  intro j
  let ρ := (L.model (π j)).representation
  have hfin : FiniteDimensional ℂ (functionals M.radical (M.character ψ) ρ) := by
    rcases hd j with hzero | hone
    · exact Module.Finite.of_finite
    · exact Module.finite_of_finrank_eq_succ hone
  have hstab : R.Stabilizes M.radical (M.character ψ) ρ :=
    rodierRestriction M.radical (M.character ψ) R.K R.η R.t ρ (R.space ρ)
      hχ R.compact hη hfil (π j).property.1 hfin (fun _ _ => Iff.rfl)
  obtain ⟨c, hloc⟩ := hexp (π j) (ht j) (hd j)
  exact (rodierCoefficient h P.D P.A.nil R (π j) c hsq hR hstab hloc).2.2 ()

private theorem outer_distribution {W : Type u} [Group W] [TopologicalSpace W]
    (B : PacketTable.{u,v,w,i,g,r,o} (none : Option (Quadratic W)))
    (x : Key (none : Option (Quadratic W))) (s : A (B.P x).I)
    (ε : (B.group x).X) (φ : HarmonicAnalysis.SchwartzBruhat (B.group x).identity.toSubgroup)
    (hk : B.C.kind (B.P x).group = .evenO) (ha : (B.P x).sArthur = 0)
    (htr : ∀ π : LocalGroup.Irr.{g,r} (B.group x),
      B.S.theta (B.P x).group π (outerTest (B.group x) ε φ) = cosetTrace (B.group x) ε π φ) :
    B.S.distribution (B.P x) (B.packet x) s (outerTest (B.group x) ε φ) =
      (2 : ℂ)⁻¹ * ∑ j, B.sign x j s * cosetTrace (B.group x) ε ((B.packet x).label j) φ := by
  simp only [ECR.Spectrum.distribution, hk, ECR.Kind.index, Nat.cast_ofNat, ha, add_zero]
  apply congrArg ((2 : ℂ)⁻¹ * ·)
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (B.sign x j s * ·) (htr ((B.packet x).label j))

theorem twistedGeneric : TwistedGenericStatement.{u,v,w,i,g,r,o,a} := by
  intro F _ _ _ _ _ _ W _ _ B x D s _ p q d M O P ψ ϖ hnorm hcont hψ hϖ hindex
    hpresent htemp hs _ _ hmatch hgeom hsplit hlie hlifts hord hcompact
  obtain ⟨_, _, η, hη, -, hx, -⟩ := hindex
  have hk : B.C.kind (B.P x).group = .evenO := by
    rw [B.kind, B.group_eq, hx]
    rfl
  have hdeg : 0 < x.G.degree := by
    rw [hx, Index.degree]
    exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  obtain ⟨_, _, -, -, -, -, -, -, -, hpos, hneg, ha, hap, han, -⟩ :=
    oddFactors B x D s hk hpresent htemp hs
  obtain ⟨h, hsq, hout⟩ := reflection M ψ
  obtain ⟨hup, hun, he, hg⟩ := hord
  let b := fun j => indicator (H := positiveGroup B x D s) M.pos ψ ((D.E x s).posPacket.label j)
  let c := fun j => indicator (H := negativeGroup B x D s) M.neg ψ ((D.E x s).negPacket.label j)
  have hb : Single b := single_indicator (H := positiveGroup B x D s) M.pos ψ
    (D.E x s).posPacket.label hup
  have hc : Single c := single_indicator (H := negativeGroup B x D s) M.neg ψ
    (D.E x s).negPacket.label hun
  have tests {J : Type o} [Finite J] (π : J → LocalGroup.Irr.{g,r} (B.group x))
      (ht : ∀ j, (B.group x).Tempered (π j))
      (hd : ∀ j, AtMostOne M.radical (M.character ψ) ((B.group x).model (π j)).representation) :
      ∃ (f : B.S.Test (B.P x).group) (y : (D.E x s).Tests),
        B.S.Support (B.P x) s f ∧ (D.E x s).Matches f y ∧ (D.E x s).value y = 1 ∧
        (∀ j, ActsBy M.epsilon M.radical (M.character ψ) ((B.group x).model (π j)).representation
          (B.S.theta (B.P x).group (π j) f)) ∧
        ((∀ i : (B.packet x).Occ, ∃ j, π j = (B.packet x).label i) →
          DetectsOuterGeneric B x D s M.epsilon M.radical (M.character ψ)) := by
    have hπ := family_expansion P h hsq hlifts.2.2.2.1 hcompact π ht hd
    obtain ⟨f, g, k, hf, horb, tf, tg, tk⟩ :=
      localTest O P ψ ϖ π (D.E x s).posPacket.label (D.E x s).negPacket.label
        (fun j => whittakerTrace h ((B.group x).model (π j)).representation) b c
        hnorm hcont hψ hϖ hgeom hsplit hlie hlifts hπ he hg
    have hsup : B.S.Support (B.P x) s f := fun _ =>
      ⟨fun hin => (hs hin).elim, fun _ => hf⟩
    let y : (D.E x s).Tests :=
      (⟨g, fun z hz => (hz (M.pos_component z)).elim⟩,
       ⟨k, fun z hz => (hz (M.neg_component z)).elim⟩)
    have hm := (hmatch f y hsup).mpr horb
    exact ⟨f, y, hsup, hm, packetDetection B x D s h π b c f y hsq hd hpos hneg hap han
      hb hc hsup hm tf tg tk⟩
  constructor
  · intro J _ π ht hd
    obtain ⟨f, y, hsup, hm, hv, hact, -⟩ := tests π ht hd
    obtain ⟨chart, trace⟩ := outerCosetTrace B x s M.epsilon hk hdeg hs hout
    obtain ⟨φ, rfl, -⟩ := (chart f).mp hsup
    have htr := (trace φ).2
    exact ⟨φ, y, hsup, hm, hv, outer_distribution B x s M.epsilon φ hk ha htr,
      fun j => ⟨htr (π j), hact j⟩⟩
  · rintro ht ⟨j, k, -, hdim⟩
    have hd (l : (B.packet x).Occ) : AtMostOne M.radical (M.character ψ) (packetRep B x l) := by
      by_cases hl : l = j ∨ l = k
      · exact Or.inr ((hdim l).1 hl)
      · exact Or.inl ((hdim l).2 (fun e => hl (.inl e)) (fun e => hl (.inr e)))
    obtain ⟨_, _, -, -, -, -, hdet⟩ := tests (B.packet x).label ht hd
    exact hdet (fun l => ⟨l, rfl⟩)

end Langlands.Endoscopy.Outer
