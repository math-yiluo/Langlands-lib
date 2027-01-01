import Langlands.Stabilization.Local.WeightedPadic.PrimitiveConstituent
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveTransport
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedProof

/-! # Level finiteness for primitive twisted tempered pairs -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section Reflection
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Cancel the two character twists so fullness can be used on the original
representation. Only objectwise isomorphisms are needed. -/
private theorem reflect_transport (I : SmoothRep.{0,0,u} ℂ H ⥤ SmoothRep.{0,0,u} ℂ G)
    [I.Faithful] (W U B : SmoothRep.{0,0,u} ℂ H ⥤ SmoothRep.{0,0,u} ℂ H)
    (V T : SmoothRep.{0,0,u} ℂ G ⥤ SmoothRep.{0,0,u} ℂ G)
    (uw : ∀ A, U.obj (W.obj A) ≅ A) (wu : ∀ A, W.obj (U.obj A) ≅ A)
    (tv : ∀ D, T.obj (V.obj D) ≅ D) (c : ∀ A, V.obj (I.obj A) ≅ I.obj (W.obj A))
    {R A : SmoothRep.{0,0,u} ℂ H} (hf : FullAt I R) (s : Summand A R) (b : W.obj R ≅ B.obj R)
    (e : I.obj (W.obj A) ≅ I.obj (B.obj A)) : Nonempty (W.obj A ≅ B.obj A) := by
  let J := B ⋙ U
  let r : J.obj R ≅ R := U.mapIso b.symm ≪≫ uw R
  let s' : Summand (J.obj A) R := ⟨J.map s.i ≫ r.hom,r.inv ≫ J.map s.r,by
    rw [Category.assoc,r.hom_inv_id_assoc,← J.map_comp,s.ir,J.map_id]⟩
  let v : V.obj (I.obj A) ≅ V.obj (I.obj (J.obj A)) :=
    c A ≪≫ e ≪≫ I.mapIso (wu (B.obj A)).symm ≪≫ (c (J.obj A)).symm
  obtain ⟨j⟩ := hf.reflect s s' ((tv _).symm ≪≫ T.mapIso v ≪≫ tv _)
  exact ⟨W.mapIso j ≪≫ wu (B.obj A)⟩

end Reflection

variable (X : SourceSpace F)

private theorem inverse_open : IsOpen ((X.D.ω⁻¹).ker : Set (rationalPoints X.G)) := by
  have h : (X.D.ω⁻¹).ker = X.D.ω.ker := by ext g; simp
  rw [h]
  exact (sourceCharacter X).isOpen_ker

private abbrev untwisting := SmoothRep.twistFunctor.{0,0,u} X.D.ω⁻¹ (inverse_open X)

private def cancel_left (π : SmoothRep.{0,0,u} ℂ (rationalPoints X.G)) :
    (untwisting X).obj ((twisting X).obj π) ≅ π :=
  SmoothRep.mkIso (equivOfRepresentationEq (twist_inv_twist X.D.ω π.representation))

private def cancel_right (π : SmoothRep.{0,0,u} ℂ (rationalPoints X.G)) :
    (twisting X).obj ((untwisting X).obj π) ≅ π :=
  SmoothRep.mkIso (equivOfRepresentationEq (twist_twist_inv X.D.ω π.representation))

private theorem operator_of_iso (π : SmoothRep.{0,0,u} ℂ (rationalPoints X.G))
    (e : (twisting X).obj π ≅ (pulling X).obj π) :
    ∃ T : π ≃ₗ[ℂ] π, ∀ g v, π.representation (rationalPoints.mapEquiv X.α g) (T v) =
      (X.D.ω g : ℂ) • T (π.representation g v) := by
  let T := SmoothRep.equivOfIso e
  refine ⟨T.toLinearEquiv,fun g v => ?_⟩
  have h := LinearMap.congr_fun (T.isIntertwining' g) v
  change T ((X.D.ω g : ℂ) • π.representation g v) =
    π.representation (rationalPoints.mapEquiv X.α g) (T v) at h
  rw [map_smul] at h
  exact h.symm

variable {X} {Y : SourceSpace F}

/-- A confined support presents the original pair as a whole ordinary induction
with a twisting operator on its irreducible inducing representation. -/
theorem full_induction (hX : AdmissibleCharacter X) (τ : TemperedOmega.{u} X)
    (ht : τ.π.IsIrreducible) (P : ParabolicDatum X.G)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) (hs : Discrete σ) (ho : Occurs τ P σ)
    (L : SourceLevi X Y) (hL : Confines X P σ L) : FullInduction τ L := by
  obtain ⟨A,hA⟩ := exists_intermediate (P := P) (L := L) hL.1
  obtain ⟨D⟩ := A.constituent τ σ hs ho hL hA
  obtain ⟨b⟩ := A.symmetry σ hX hs hL hA
  have := faithful_induce.{u} L
  obtain ⟨e⟩ := reflect_transport (induce L) (twisting Y) (untwisting Y) (pulling Y)
    (twisting X) (untwisting X) (cancel_left Y) (cancel_right Y) (cancel_left X) (twist_induce L)
    (A.full σ hs hL hA) D.summand b (induced_symmetry L τ D.ρ D.iso)
  exact ⟨D.ρ,D.irreducible ht,D.tempered hs,D.unitary hs,⟨SmoothRep.equivOfIso D.iso⟩,
    operator_of_iso Y D.ρ e⟩

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open Aubert.General.RepresentedParabolic

universe u

/-- At every compact open level the primitive twisted tempered pairs occupy
only finitely many classes modulo imaginary twist. -/
theorem primitiveFiniteness : PrimitiveFiniteness.{u} := by
  apply Support.primitiveFiniteness_of_full_induction normalizedExponentAnalyticTempered
  intro F _ _ _ _ _ X Y hX τ ht P σ hs ho L hL
  exact Support.full_induction hX τ ht P σ hs ho L hL

end Langlands.Stabilization.Local.WeightedPadic.Generation
