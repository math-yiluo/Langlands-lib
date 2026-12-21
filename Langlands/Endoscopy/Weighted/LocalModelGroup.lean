import Langlands.Endoscopy.Weighted.LocalModelTwist
import Langlands.GroupScheme.Reductive.BaseChange

/-! # The twisted group over the integers of a local field and its integral data -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Nonstandard Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj ValuativeRel

universe u

section TwistData

variable {X : Scheme.{u}} {k : Type u} [Field k] (D : BasedDatum.{u,u,u})
  (f : X ⟶ Spec (.of k)) (ρ : EtaleRightTorsor X (basedAutomorphisms D.datum D.base))

/-- A twisted torus, a twisted pinned group and the descended torus inclusion: the torus is
affine over `X`, the group is reductive over `X`, and in every frame the inclusion is the
base-changed split torus inclusion. -/
theorem exists_twistData :
    ∃ (B : TwistedGroup ρ (torusAction D f)) (H : PinnedForm D f ρ) (j : B.bundle ⟶ H.bundle),
      IsAffineHom B.bundle.X.hom ∧ IsReductive H.bundle ∧
      ∀ {T : Over X} (e : ρ.F.obj (op T))
        (x : T ⟶ ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp).X),
        B.chart e x ≫ j.hom.hom =
          H.chart e (x ≫ ((GroupScheme.baseChange f).map (splitPinning D k).inclusion).hom.hom) := by
  obtain ⟨B, hB⟩ := exists_torusTwist D f ρ
  obtain ⟨H, -⟩ := PinnedForm.exists_of_descent affineTwist twistMap groupTwist D f ρ
  obtain ⟨j, hj⟩ := exists_torusMap B H
  exact ⟨B, H, j, hB, (pinnedForm D f ρ H).isReductive, hj⟩

end TwistData

section Integral

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The integers of a local field of characteristic `p` have characteristic `p`. -/
theorem charP_integers (p : ℕ) [CharP F p] : CharP ↥𝒪[F] p := by
  have hinj := IsFractionRing.injective ↥𝒪[F] F
  refine ⟨fun x => ?_⟩
  rw [← CharP.cast_eq_zero_iff F p x, ← map_natCast (algebraMap ↥𝒪[F] F) x]
  exact ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩

/-- The prime field, lifted to the universe of `F`, maps to the integers of `F`. -/
def primeFieldMap (p : ℕ) [Fact p.Prime] [CharP F p] : ULift.{u} (ZMod p) →+* ↥𝒪[F] :=
  letI := charP_integers F p
  (ZMod.castHom (dvd_refl p) ↥𝒪[F]).comp ULift.ringEquiv.toRingHom

/-- The structure morphism of `Spec 𝒪[F]` to the spectrum of the prime field. -/
def primeFieldBase (p : ℕ) [Fact p.Prime] [CharP F p] :
    Spec (CommRingCat.of ↥𝒪[F]) ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod p))) :=
  Spec.map (CommRingCat.ofHom (primeFieldMap F p))

variable {F}

/-- A smooth affine group scheme over `𝒪[F]` is an integral model of its generic fibre, with the
identity as generic identification. -/
def integralModel (H : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) [IsAffineHom H.X.hom]
    [Smooth H.X.hom] :
    IntegralModel ↥𝒪[F] F ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj H) where
  group := H
  genericIso := Iso.refl _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem integralModel_isSmooth (H : GroupScheme (Spec (CommRingCat.of ↥𝒪[F])))
    [IsAffineHom H.X.hom] [Smooth H.X.hom] : (integralModel H).IsSmooth :=
  inferInstanceAs (Smooth H.X.hom)

end Integral

section CopyTransport

variable {Γ Γ' : Type*} [Group Γ] {D : BasedDatum} (σ : Γ →* D.datum.Aut) (B : D.datum.Base)
  (hB : ∀ g, σ g ∈ basedAutomorphisms D.datum B)

/-- Data identifying a root datum with the copy of `D` transport to data identifying it with
`D` itself, with the action of `σ` in place of the action on the copy. -/
theorem copy_transport (τ : Γ' → Γ) {R L N : Type*} [AddCommGroup L] [AddCommGroup N]
    (P : RootDatum R L N) (act : Γ' → L → L)
    (weight' : (copy.{u} D B).X ≃ₗ[ℤ] L) (index' : R ≃ (copy.{u} D B).I)
    (root' : ∀ i, weight' ((copy.{u} D B).datum.root (index' i)) = P.root i)
    (pairing' : ∀ i χ, P.toLinearMap (weight' χ) (P.coroot i) =
      (copy.{u} D B).datum.toLinearMap χ ((copy.{u} D B).datum.coroot (index' i)))
    (action' : ∀ s χ, act s (weight' χ) =
      weight' ((copyAction.{u} σ B hB (τ s)).val.weightEquiv χ)) :
    ∃ (weight : D.X ≃ₗ[ℤ] L) (index : R ≃ D.I),
      (∀ i, weight (D.datum.root (index i)) = P.root i) ∧
      (∀ i χ, P.toLinearMap (weight χ) (P.coroot i) =
        D.datum.toLinearMap χ (D.datum.coroot (index i))) ∧
      ∀ s χ, act s (weight χ) = weight ((σ (τ s)).weightEquiv χ) := by
  let e := toCopy.{u} D B
  refine ⟨e.weightEquiv.trans weight', index'.trans e.indexEquiv.symm, fun i => ?_,
    fun i χ => ?_, fun s χ => ?_⟩
  · have h := RootPairing.Hom.root_weightMap_apply D.datum (copy.{u} D B).datum
      (e.indexEquiv.symm (index' i)) e.toHom
    simp only [LinearEquiv.trans_apply, Equiv.trans_apply]
    rw [RootPairing.Equiv.weightEquiv_apply, h]
    simpa using root' i
  · have h := RootPairing.Equiv.coroot'_weightEquiv e (e.indexEquiv.symm (index' i)) χ
    simp only [LinearEquiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at h ⊢
    rw [pairing']
    simpa [RootPairing.coroot'] using h
  · simp only [LinearEquiv.trans_apply]
    rw [action', copyAction_weightEquiv]

end CopyTransport

end Langlands.Endoscopy.Weighted.LocalModel
