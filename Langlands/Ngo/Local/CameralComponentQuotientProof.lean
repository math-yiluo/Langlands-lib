import Langlands.Ngo.Local.CameralComponentQuotient
import Langlands.GroupScheme.Loop.NeutralComponentsProof

/-! # Passing from neutral components to full Picard components -/

noncomputable section
universe u v r t z
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.IdentityComponent Langlands.Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Local
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum Multiplicative

namespace LoopQuotient

private theorem finite_ker {A B C Λ : Type*} [Group A] [Group B] [Group C] [Group Λ]
    [Finite A] (δ : A →* B) (p : B →* C) (e : B ≃* Λ) (h : Function.MulExact δ p) :
    Finite (p.comp e.symm.toMonoidHom).ker := by
  let g : A → (p.comp e.symm.toMonoidHom).ker := fun a => ⟨e (δ a), by
    change p (e.symm (e (δ a))) = 1
    rw [e.symm_apply_apply]
    exact (h _).mpr ⟨a, rfl⟩⟩
  apply Finite.of_surjective g
  intro m
  obtain ⟨a, ha⟩ := (h (e.symm m.val)).mp m.property
  exact ⟨a, Subtype.ext ((congrArg e ha).trans (e.apply_symm_apply _))⟩

private theorem of_boundary {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
    [IsCommMonObj J.X] [IsCommMonObj G.X] [Smooth J.X.hom] [Smooth G.X.hom]
    [IsAffineHom J.X.hom] [IsAffineHom G.X.hom] (i : J ⟶ G)
    {Λ : Type v} [Group Λ] (v : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →* Λ)
    (S : Set Λ) (hi : Function.Surjective (targetLoop i))
    (P : IndSchemePresentation (grassmannian J)) (U : IndSchemePresentation (grassmannian G))
    (hU : U.FiniteType) :
    let A := CommAlgCat.of (CommRingCat.of K) K
    let X := (Picard.functorOfTwists ht J).obj A
    let Y := (Picard.functorOfTwists ht G).obj A
    letI : TopologicalSpace X := P.geometricTopology
    letI : TopologicalSpace Y := U.geometricTopology
    ∀ [SeparatelyContinuousMul X] [SeparatelyContinuousMul Y]
      (p : X →* Y) (hp : Continuous p), (∀ z, p z = (mapGroupOfTwists ht i).app A z) →
      let m := componentMap p hp
      ∀ {B : Type u} [Group B] [Finite B] (δ : B →* ComponentGroup X),
      Function.Surjective m → Function.MulExact δ m →
      ∀ e : ComponentGroup X ≃* Λ,
      (∀ x, e (componentProjection X (picardLoop ht J A x)) = v (targetLoop i x)) →
      (∀ x, m x = 1 ↔ e x ∈ S) → HasLoopComponentQuotient ht G v S := by
  intro A X Y _ _ p hp hpApp m B _ _ δ hs hδ e he hk
  let : TopologicalSpace X := P.geometricTopology
  let : TopologicalSpace Y := U.geometricTopology
  let q := m.comp e.symm.toMonoidHom
  refine ⟨?_, U, hU, inferInstance, q, hs.comp e.symm.surjective, finite_ker δ m e hδ, ?_, ?_⟩
  · intro a
    obtain ⟨z, rfl⟩ := e.surjective a
    obtain ⟨w, rfl⟩ := (componentGroup_spec.{_,0} X).1 z
    obtain ⟨x, rfl⟩ := picardLoop_surjective J ht w
    exact ⟨targetLoop i x, (he x).symm⟩
  · intro x
    obtain ⟨y, rfl⟩ := hi x
    change m (e.symm (v (targetLoop i y))) = _
    rw [← he, e.symm_apply_apply]
    change componentProjection Y (p (picardLoop ht J A y)) = _
    rw [hpApp]
    exact congrArg (componentProjection Y) (extendClass_ofLoop ht i (A := A) y)
  · intro a
    change m (e.symm a) = 1 ↔ _
    rw [hk, e.apply_symm_apply]

end LoopQuotient

set_option maxHeartbeats 1150000 in
theorem cameralComponentQuotient : CameralComponentQuotientStatement.{u,v,r,t,z} := by
  constructor
  · intro K _ _ ht G H _ _ _ d Λ _ v h
    obtain ⟨J, i, _, _, _, _, P, U, _, hu, hfin, _, hi, _, _, δ, p, hp, _, happ, _, _, _, _,
      hs, hex, e, he, _, _, hr, _⟩ := h
    let A := CommAlgCat.of (CommRingCat.of K) K
    let : TopologicalSpace ((Picard.functorOfTwists ht J).obj A) := P.geometricTopology
    let : TopologicalSpace ((Picard.functorOfTwists ht G).obj A) := U.geometricTopology
    refine LoopQuotient.of_boundary ht i v _ hi.2 P U hu p hp.continuous happ _ hs hex e he ?_
    intro x
    refine (hex x).trans (Iff.trans ?_ (hr (e x)))
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨_, ⟨y, rfl⟩, congrArg e hy⟩
    · rintro ⟨b, ⟨y, hy⟩, hb⟩
      exact ⟨y, hy.trans (e.injective hb)⟩
  · intro K L _ _ _ _ _ _ _ D I _ θ π C _ _ ρ y ht G H _ _ _ d l f h
    obtain ⟨J, i, _, _, _, _, P, U, _, hu, hfin, _, hi, _, _, δ, p, hp, _, happ, _, _, _, _,
      hs, hex, e, he, _, _, _, _, hk, _⟩ := h
    let A := CommAlgCat.of (CommRingCat.of K) K
    let : TopologicalSpace ((Picard.functorOfTwists ht J).obj A) := P.geometricTopology
    let : TopologicalSpace ((Picard.functorOfTwists ht G).obj A) := U.geometricTopology
    exact LoopQuotient.of_boundary ht i (f.comp l) _ hi.2 P U hu p hp.continuous happ _ hs hex e he hk

end Langlands.Ngo.Local
