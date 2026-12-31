import Langlands.Endoscopy.TransferFactor.WeilZConjugacy
import Langlands.Endoscopy.TransferFactor.WeilZRelativeProof
import Langlands.Endoscopy.TransferFactor.WeilInnerConjugacyProof
import Langlands.GroupScheme.Torus.ZExtensionPointSurjectivityProof

/-! # Conjugacy invariance of the descended relative factor -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

namespace ZTransferData

open Langlands.Endoscopy.TransferFactor.Weil.Inner

/-- Re-embed a centralizing torus at a geometric conjugate, which need not
come with a chosen torus. The conjugator carries the inclusion to an
`F`-morphism because its Galois differences centralize the original point. -/
private theorem move_torus {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ H}
    (hi : IsMaximalTorus i) {t : affinePoints T.toGrp (CommAlgCat.of F F)}
    {h h₁ : affinePoints H (CommAlgCat.of F F)}
    (ht : affinePointsTarget _ i (CommAlgCat.of F F) t = h)
    (hc : CentralizerLeImage F K i h) (a : affinePoints H (CommAlgCat.of F K))
    (ha : GaloisPoint.extend F K H h₁ = a * GaloisPoint.extend F K H h * a⁻¹) :
    ∃ j : T.toGrp ⟶ H, affinePointsTarget _ j (CommAlgCat.of F F) t = h₁ ∧
      ∀ y, affinePointsTarget _ j (CommAlgCat.of F K) y =
        a * affinePointsTarget _ i (CommAlgCat.of F K) y * a⁻¹ := by
  have hgal (σ : K ≃ₐ[F] K) : a⁻¹ * GaloisPoint.conjugate F K H σ a ∈
      (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range := by
    have he := congrArg (GaloisPoint.conjugate F K H σ) ha
    rw [map_mul, map_mul, map_inv, GaloisPoint.conjugate_extend,
      GaloisPoint.conjugate_extend] at he
    apply hc
    let b := GaloisPoint.conjugate F K H σ a
    let x := GaloisPoint.extend F K H h
    calc a⁻¹ * b * x = a⁻¹ * (b * x * b⁻¹) * b := by group
      _ = a⁻¹ * (a * x * a⁻¹) * b := by rw [← he, ha]
      _ = x * (a⁻¹ * b) := by group
  obtain ⟨j, _, hj⟩ := exists_isMaximalTorus_conj i hi a hgal
  refine ⟨j, ?_, hj⟩
  apply GaloisPoint.extend_injective F K H
  rw [← affinePointsTarget_galoisExtend, hj, affinePointsTarget_galoisExtend, ht, ha]

variable {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L L₁ : Generic.MatrixLGroup W}
  {D : StandardEndoscopicDatum L} {D₁ : StandardEndoscopicDatum L₁}
  {q : W →* (K ≃ₐ[F] K)}
  {G G' H G₁ G₁' H₁ : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [IsAffineHom G₁.X.hom] [IsAffineHom G₁'.X.hom] [IsAffineHom H₁.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType G₁.X.hom] [LocallyOfFiniteType H₁.X.hom]
  {a₁ : AlgebraicFundamentalGroup.Choice F G₁} [IsAffineHom a₁.cover.X.hom]
  [LocallyOfFiniteType a₁.cover.X.hom]
  {z : ZTransferData D D₁ q G G' H G₁ G₁' H₁ a₁} {v : AbsoluteValue F ℝ}
  {h h₁ h' : affinePoints H₁ (CommAlgCat.of F F)} {g g₁ g' : affinePoints G' (CommAlgCat.of F F)}
  {x : affinePoints G₁' (CommAlgCat.of F F)} {r : ℂ}

/-- Transport the matching lift of a witnessed value by a rational conjugator
upstairs and a geometric conjugator on the endoscopic side. -/
theorem conjugate_lift (hr : z.IsRelativeFactorValue v h g h' g' r)
    (hx : z.IsImageLift h g x)
    (a : affinePoints H₁ (CommAlgCat.of F K))
    (ha : GaloisPoint.extend F K H₁ h₁ = a * GaloisPoint.extend F K H₁ h * a⁻¹)
    (b : affinePoints G₁' (CommAlgCat.of F F))
    (hb : g₁ = affinePointsTarget G₁' z.p' (CommAlgCat.of F F) b * g *
      (affinePointsTarget G₁' z.p' (CommAlgCat.of F F) b)⁻¹) :
    z.IsImageLift h₁ g₁ (b * x * b⁻¹) := by
  refine ⟨by rw [map_mul, map_mul, map_inv, hx.1, hb], ?_⟩
  -- The relative invariant supplies a conjugator from the cover for this particular lift.
  obtain ⟨hg, -, _, hx', -⟩ := hr.2.2
  obtain ⟨c, _, _, _, _, hc, _⟩ := at_lifts hr hx hx'
  obtain ⟨_, _, ⟨_, _, ⟨k, _, _, _, hk, _, _⟩, _⟩, _, _⟩ :=
    hc.deltaIIIOne.choose_spec
  have hreg := (regular_lift z.extG' hx.1 hg).1
  have hrc := isStronglyRegularPoint_imageInG a₁ c
    (centralizerLeTorus_of_inner z.transfer.reductive (sc a₁ c) z.ψ₁ hreg c.image k hk)
  have hcent := endoscopicCentralizerLeTorus F K W L₁.untwisted 1 D₁ q G₁ H₁ a₁ z.dsc
    z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁ z.sG₁ z.sH₁ z.transfer h c.imageInG c hrc hc.choice
  obtain ⟨y, e, yH, eH, he, heH, hf⟩ := hc.choice.admissible
  have : Smooth H₁.X.hom := z.transfer.reductiveH.smooth
  have hi := conjugatingIsoMaximalTorus F K H₁ z.transfer.reductiveH z.dH₁ c.torusH
    c.inclusionH yH eH heH
  obtain ⟨j, hp, hj⟩ := move_torus hi hc.choice.point hcent a ha
  -- Keep the map between abstract tori. The factor B⁻¹ undoes conjugation by b
  -- after applying the twist, so the quasi-split image also stays fixed.
  let B := z.ψ₁ (GaloisPoint.extend F K G₁' b)
  let C := coverPoints F K a₁ k
  refine ⟨c.torus, c.torusH, c.inclusion, j, c.embedding, c.point, C * B⁻¹,
    ⟨y, e, a * yH, eH, he, LocalConjugacy.move_conjugator hj heH, hf⟩, hp, ?_⟩
  rw [map_mul (GaloisPoint.extend F K G₁'), map_mul (GaloisPoint.extend F K G₁'),
    map_inv (GaloisPoint.extend F K G₁'), map_mul z.ψ₁, map_mul z.ψ₁, map_inv z.ψ₁]
  calc _ = C * z.ψ₁ (GaloisPoint.extend F K G₁' x) * C⁻¹ := by unfold B; group
    _ = _ := hk

end ZTransferData

open ZTransferData

/-- Langlands–Shelstad 4.1.C under the matching prescription of §4.4. -/
theorem zConjugacy : ZConjugacyStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ W _ _ L L₁ D D₁ q G G' H G₁ G₁' H₁
    _ _ _ _ _ _ _ _ _ _ a₁ _ _ z v h h₁ h' g g₁ g' r r₁ ha hb hr hr₁
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b₀, hb₀⟩ := hb
  obtain ⟨b, hb⟩ : ∃ b, affinePointsTarget G₁' z.p' (CommAlgCat.of F F) b = b₀ :=
    zExtensionPointSurjectivity F F G' ⟨z.Z, G₁', z.i', z.p', z.extG'⟩ b₀
  by_cases hm : z.Matches h g
  · obtain ⟨x, hx⟩ := hm
    have hx₁ := conjugate_lift (g₁ := g₁) hr hx a ha b (by rw [hb, hb₀])
    -- Use the reference lift from the first witness for both applications of at_lifts.
    obtain ⟨hg, hg', x', hx', -⟩ := hr.2.2
    exact innerFormRelativeFactorConjugacyCharZero F K W L₁ D₁ q G₁ G₁' H₁ a₁
      z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁ z.sG₁ z.sH₁ v z.ψ₁ z.inner₁.choose
      z.transfer z.geometric₁ h h₁ h' x (b * x * b⁻¹) x' r r₁
      (regular_lift z.extG' hx.1 hg).1 (regular_lift z.extG' hx'.1 hg').1 ⟨a, ha⟩ ⟨b, rfl⟩
      (at_lifts hr hx hx') (at_lifts hr₁ hx₁ hx')
  -- Any match on the conjugate side would transport back using the second witness.
  have hm₁ : ¬z.Matches h₁ g₁ := by
    rintro ⟨x, hx⟩
    refine hm ⟨_, conjugate_lift hr₁ hx a⁻¹ ?_ b⁻¹ ?_⟩
    · rw [ha]; group
    · rw [map_inv, hb, hb₀]; group
  exact (zero_of_no_match hr hm).trans (zero_of_no_match hr₁ hm₁).symm

end Langlands.Endoscopy.TransferFactor.Weil

