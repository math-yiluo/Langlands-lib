import Langlands.Endoscopy.TwistedAubert.BlockCell
import Langlands.Representation.Induction.StructuralProof
import Langlands.Representation.Aubert.TransitionMaps

/-! # Inducing a map with a specified pointwise image -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.CellMap
open Induction GeneralLinear Aubert
universe u v w

private theorem lift_range {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (hc : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G,
      IsCompact (L : Set G) ∧ L.toSubgroup ≤ K.toSubgroup)
    (P : Subgroup G) (hp : IsClosed (P : Set G))
    {X : Type v} [AddCommGroup X] [Module ℂ X] {Y : Type w} [AddCommGroup Y] [Module ℂ Y]
    (σ : Representation ℂ P X) (τ : Representation ℂ P Y) (hs : IsSmooth σ)
    (i : σ.IntertwiningMap τ) (f : SmoothFunctions P τ)
    (hf : ∀ g, ∃ x, i x = eval P τ f g) :
    ∃ x, smoothInducedMap P i x = f := by
  let r := i.range.toRepresentation
  let a : σ.IntertwiningMap r :=
    { toLinearMap := i.toLinearMap.rangeRestrict
      isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext (i.isIntertwining _ _ g x) }
  let b : r.IntertwiningMap τ :=
    { toLinearMap := (LinearMap.range i.toLinearMap).subtype
      isIntertwining' := fun _ => rfl }
  have ha : Function.Surjective a := i.toLinearMap.surjective_rangeRestrict
  have hb : Function.Injective b := Subtype.val_injective
  have hr : IsSmooth r := by
    intro y
    obtain ⟨x,rfl⟩ := ha y
    obtain ⟨K,hK⟩ := hs x
    exact ⟨K, fun k => (a.isIntertwining _ _ k.val x).symm.trans (congrArg a (hK k))⟩
  have hi (g : G) : ∃ y, b y = eval P τ f g := by
    obtain ⟨x,hx⟩ := hf g
    exact ⟨a x, hx⟩
  obtain ⟨x,hx⟩ := smoothInductionSurjectivity G hc P hp X _ σ r hs hr a ha
    (injectiveLift P b hb f hi)
  refine ⟨x, structural_smooth_ext P fun g => ?_⟩
  change b (eval P r (smoothInducedMap P a x) g) = _
  rw [hx, injectiveLift_eval]

set_option maxHeartbeats 800000 in
/-- The half-modulus in the source covariance exactly cancels the inverse
half of the Jacquet action. The induced map reaches every section with
values in the coefficient image. -/
theorem induce {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (D : F.TopologicalData)
    {n : ℕ} (B C : BlockShape n) (he : B = C) : letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    ∀ (X : SmoothRep.{0,u,max u v} ℂ (B.Levi F.Carrier))
      {Y : Type w} [AddCommGroup Y] [Module ℂ Y]
      (ρ : Representation ℂ (GeneralLinear n F.Carrier) Y) (i : X →ₗ[ℂ] C.JacquetModule ρ),
      (∀ t, ∃ y, i t = C.jacquetMk ρ y ∧ ∀ m : B.Levi F.Carrier,
        (D.leviHalfModulus B m : ℂ) • i (X.representation m t) =
          C.jacquetMk ρ (ρ (B.leviEmbedding F.Carrier m) y)) →
      let σ := covariance D B X
      let τ := Transition.inducing D C ρ
      ∃ j : (Induction.smoothInduced (B.parabolic F.Carrier) σ).IntertwiningMap (Transition.term D C ρ),
        (∀ v g, Induction.eval _ τ (j v) g = i (Induction.eval _ σ v g)) ∧
        ∀ f, (∀ g, ∃ t, i t = Induction.eval _ τ f g) → ∃ v, j v = f := by
  subst C
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearTopologicalGroup n
  let := D.generalLinearT2Space n
  intro X Y _ _ ρ i hi σ τ
  let a : σ.IntertwiningMap τ :=
    { toLinearMap := i
      isIntertwining' := fun b => LinearMap.ext fun t => by
        obtain ⟨y,hy,hm⟩ := hi t
        change i ((D.leviHalfModulus B (B.leviProjection F.Carrier b) : ℂ) •
          X.representation (B.leviProjection F.Carrier b) t) = Transition.inducing D B ρ b (i t)
        rw [map_smul, hm, hy, Transition.inducing_mk, Parabolic.FirstAdjointness.jacquetMk_parabolic] }
  refine ⟨smoothInducedMap _ a, fun _ _ => rfl, ?_⟩
  intro f hf
  refine lift_range ?_ _ (B.isClosed_parabolic F.Carrier) σ τ ?_ a f hf
  · intro K
    let L := D.generalLinearCompactOpen n K (K.isOpen.mem_nhds K.one_mem)
    exact ⟨L.1,L.2.1,L.2.2⟩
  · let χ := B.inflateCharacter (D.leviHalfCharacter B)
    exact (isSmooth_twist_iff χ.toMonoidHom _ χ.isOpen_ker).mpr
      (isSmooth_comp (B.leviProjection F.Carrier)
        (B.leviProjectionContinuous F.Carrier).continuous X.isSmooth)

end Langlands.Endoscopy.TwistedAubert.CellMap
