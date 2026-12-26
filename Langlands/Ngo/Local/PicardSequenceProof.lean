import Langlands.Ngo.Local.PicardSequence
import Langlands.Ngo.Local.DiscPicard
import Langlands.Ngo.Local.CameralPicardProof
import Langlands.Ngo.RegularCentralizerComparisonReduction
import Langlands.Ngo.CameralComparisonProof
import Langlands.Ngo.CameralFactorizationProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.StageBoundProof

/-! # Interpolating in the affine kernel of the normalized Picard map -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.IndSchemePresentation
open Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local
namespace PicardSequence

variable {K : Type u} [Field K]

local notation "κ" => CommRingCat.of K
local notation "A₀" => CommAlgCat.of K K
local notation "R₀" => CommAlgCat.of K (ℕ → K)

private def Lifts (F : CommAlgCat.{u} κ ⥤ CommGrpCat.{u+1})
    (P : IndSchemePresentation (F ⋙ forget CommGrpCat)) : Prop :=
  letI : TopologicalSpace (F.obj A₀) := P.geometricTopology
  ∀ x : ℕ → F.obj A₀, (∀ i, ∃ n : ℕ, 0 < n ∧ (x i) ^ n ∈ connectedComponent (1 : F.obj A₀)) →
    ∃ z : F.obj R₀, ∀ i, F.map (sequenceEval K i) z = x i

open private Langlands.IndSchemePresentation.StageBound.lift_to_affine from
  Langlands.AlgebraicGeometry.IndSchemePresentation.StageBoundProof

private theorem killed {E : Type v} [CommGroup E] [TopologicalSpace E]
    {n : ℕ} (p : E →* (Fin n → Multiplicative ℤ)) (hp : Continuous p)
    {x : E} (h : ∃ m : ℕ, 0 < m ∧ x ^ m ∈ connectedComponent (1 : E)) : p x = 1 := by
  obtain ⟨m, hm, hx⟩ := h
  apply (pow_eq_one_iff_left hm.ne').mp
  rw [← map_pow]
  have hs := (isPreconnected_connectedComponent (x := (1 : E))).image p hp.continuousOn
  exact (hs.subsingleton (Set.mem_image_of_mem p hx)
    (Set.mem_image_of_mem p mem_connectedComponent)).trans p.map_one

variable {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [Smooth H.X.hom]
  [IsCommMonObj J.X] [IsCommMonObj H.X]

local notation "F₀" => Picard.functorOfTwists (k := κ) twistedTorsorStatement

set_option maxHeartbeats 1400000 in
private theorem lifts_of_quotient (f : J ⟶ H) (hq : PicardQuotient (K := K) f)
    (P : IndSchemePresentation (k := κ) (grassmannian J))
    (U : IndSchemePresentation (k := κ) (grassmannian H)) {n : ℕ}
    (e : letI : TopologicalSpace ((F₀ H).obj A₀) := U.geometricTopology
         (F₀ H).obj A₀ ≃ₜ* (Fin n → Multiplicative ℤ)) : Lifts (F₀ J) P := by
  let : TopologicalSpace ((F₀ J).obj A₀) := P.geometricTopology
  let : TopologicalSpace ((F₀ H).obj A₀) := U.geometricTopology
  obtain ⟨_, _, Q, _, hQ, _, ⟨D⟩, _, h⟩ := hq
  let p := ((picardExtension (k := κ) twistedTorsorStatement f).app A₀).hom
  have hp : Continuous p := (h P U).1
  let t := e.toMulEquiv.toMonoidHom.comp p
  have ht : Continuous t := e.continuous.comp hp
  intro x hx
  have hl (i : ℕ) : x i ∈ Set.range (D.incl A₀) := by
    apply (D.range A₀ (x i)).mpr
    have hf : p (x i) = 1 := e.injective ((killed t ht (hx i)).trans e.map_one.symm)
    exact hf
  choose y hy using hl
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  obtain ⟨q, hq⟩ := Langlands.IndSchemePresentation.StageBound.lift_to_affine (X := Q.X) y
  refine ⟨D.incl R₀ q, fun i => ?_⟩
  exact (D.natural (sequenceEval K i) q).trans
    ((congrArg (D.incl A₀) (hq i)).trans (hy i))

end PicardSequence

open PicardSequence in
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem picardSequence : PicardSequenceStatement.{u} := by
  intro k K _ _ _ _ G _ p b χ ε c h a ha F A R P
  have := c.comm
  have := c.smooth
  have r : DiscPicardResult p b ε a := discPicard_of_factorization p b χ ε a cameralPicard
    regularCentralizerComparison cameralComparison cameralFactorization h c.adjoint
    c.characteristic c.kostant ha
  have := r.finite p b ε a
  have t := r.choose_spec.choose_spec.2.choose_spec
  obtain ⟨_, H, hH, hS, d, _, _, _, _, hq, n, _, _, _, hv⟩ := t.1
  have : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨U, hu⟩ := (t.2.2.2.2.1 H d).1
  obtain ⟨_, e, _⟩ := hv U hu
  have hl : Lifts F P := lifts_of_quotient (K := K) (n := n) _ hq P U e
  refine ⟨hl, ?_⟩
  intro Λ _ l hL x
  obtain ⟨q, hq, he⟩ := hL
  let y := fun i => (l (q (x i)))⁻¹ * x i
  have hy (i : ℕ) : q 1 = q (y i) := by
    unfold y
    rw [map_one, map_mul, map_inv, hq, inv_mul_cancel]
  obtain ⟨z, hz⟩ := hl y (fun i => by
    obtain ⟨m, hm, hmem⟩ := (he _ _).mp (hy i)
    rw [one_pow] at hmem
    exact ⟨m, hm, hmem⟩)
  refine ⟨fun i => q (x i), z, fun i => ?_⟩
  rw [hz]
  exact (mul_inv_cancel_left _ _).symm

end Langlands.Ngo.Local
