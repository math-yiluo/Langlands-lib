import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.HarishChandraHilbertIrreducibility
import Langlands.Representation.RealReductive.OrthogonalSumRegularCharacter
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Hilbert realization of an irreducible Harish-Chandra submodule -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- An irreducible Harish-Chandra submodule of an admissible unitary
Hilbert representation has an isometric Hilbert realization inside it. -/
def IrreducibleHarishChandraSubmoduleRealizationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (π : HilbertRepresentation.{v, w} G),
    IsAdmissibleLC π.action R.maximalCompact → π.IsUnitary →
    let V := π.toFrechet
    let M := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V)
      (isHarishChandraModuleOf_harishChandra R V)
    ∀ (X : GKModule.{u, v, w'} R), X.IsIrreducible →
      ∀ f : X.Space →ₗ[ℂ] M.Space, X.IsIntertwiner M f → Function.Injective f →
      ∃ (H : HilbertRepresentation.{v, w} G) (i : H.Space →ₗᵢ[ℂ] π.Space),
        let Y := GKModule.ofRepresentation H.toFrechet
          (harishChandraKAction R H.toFrechet) (harishChandraLieAction R H.toFrechet)
          (isHarishChandraModuleOf_harishChandra R H.toFrechet)
        H.IsIrreducible ∧ H.IsUnitary ∧
          (∀ g x, i (H.action g x) = π.action g (i x)) ∧ X.IsEquivalent Y

set_option maxHeartbeats 600000 in
theorem irreducibleHarishChandraSubmoduleRealization :
    IrreducibleHarishChandraSubmoduleRealizationStatement.{u, v, w, w'} R := by
  intro π hAdm hUnitary V M X hX f hf hfInj
  let W : GKStableSubspaces M.compactAction M.lieAction :=
    ⟨LinearMap.range f, by
      constructor
      · rintro k _ ⟨a, rfl⟩
        exact ⟨X.compactAction k a, hf.1 k a⟩
      · rintro Z _ ⟨a, rfl⟩
        exact ⟨X.lieAction Z a, hf.2 Z a⟩⟩
  let jV : harishChandraSpace R V →ₗ[ℂ] π.Space := (harishChandraSpace R V).subtype
  let U := W.val.map jV
  let C := U.topologicalClosure
  have hHC := isHarishChandraModuleOf_harishChandra R V
  have hClosed : IsClosed (C : Set π.Space) := U.isClosed_topologicalClosure
  have hStable (g : G) (x : π.Space) (hx : x ∈ C) : π.action g x ∈ C :=
    topologicalClosure_map_invariant hAdm hHC W.val W.prop.1 W.prop.2 g x hx
  let H := π.closedInvariantSubmodule C hClosed (fun g x => hStable g x x.prop)
  let : CompleteSpace C := hClosed.completeSpace_coe
  let i : H.Space →ₗᵢ[ℂ] π.Space := C.subtypeₗᵢ
  have hi (g : G) (x : H.Space) : i (H.action g x) = π.action g (i x) := rfl
  let p : π.Space →L[ℂ] H.Space := C.orthogonalProjectionOnto
  have hp (g : G) (x : π.Space) : p (π.action g x) = H.action g (p x) := by
    apply Subtype.ext
    exact starProjection_commutes_of_invariant π.action C hClosed hStable hUnitary g x
  let j := harishChandraMapOfIntertwiner R (π := H.toFrechet) (σ := V) i.toContinuousLinearMap hi
  let r := harishChandraMapOfIntertwiner R (π := V) (σ := H.toFrechet) p hp
  let T := r.comp f
  have hLeft (a : X.Space) : j (T a) = f a := by
    apply Subtype.ext
    change C.starProjection (f a).val = (f a).val
    exact C.starProjection_eq_self_iff.mpr (U.le_topologicalClosure
      (Submodule.mem_map_of_mem (show f a ∈ W.val from ⟨a, rfl⟩)))
  have hjInj : Function.Injective j := by
    intro a b hab
    have h := congrArg (fun z : harishChandraSpace R V => z.val) hab
    exact Subtype.ext (i.injective h)
  have hTInj : Function.Injective T := fun a b hab =>
    hfInj ((hLeft a).symm.trans ((congrArg j hab).trans (hLeft b)))
  have hRecover : C.comap jV = W.val :=
    topologicalClosure_map_comap_eq hAdm hHC W.val W.prop.1
  have hTSurj : Function.Surjective T := by
    intro b
    have hb : j b ∈ W.val := hRecover ▸ (show j b ∈ C.comap jV from b.val.prop)
    obtain ⟨x, hx⟩ := hb
    exact ⟨x, hjInj ((hLeft x).trans hx)⟩
  let Y := GKModule.ofRepresentation H.toFrechet
    (harishChandraKAction R H.toFrechet) (harishChandraLieAction R H.toFrechet)
    (isHarishChandraModuleOf_harishChandra R H.toFrechet)
  let e : X.Space ≃ₗ[ℂ] Y.Space := LinearEquiv.ofBijective T ⟨hTInj, hTSurj⟩
  have he : X.IsIntertwiner Y e.toLinearMap := by
    constructor
    · intro k a
      exact (congrArg r (hf.1 k a)).trans
        (harishChandraMapOfIntertwiner_k R (π := V) (σ := H.toFrechet) p hp k (f a))
    · intro Z a
      exact (congrArg r (hf.2 Z a)).trans
        (harishChandraMapOfIntertwiner_lie R (π := V) (σ := H.toFrechet) p hp Z (f a))
  have hY : Y.IsIrreducible := by
    let : Nontrivial X.Space := hX.1
    refine ⟨e.injective.nontrivial, fun B hK hLie => ?_⟩
    have hB := hX.2 (B.comap e.toLinearMap)
      (fun k a ha => by
        change e (X.compactAction k a) ∈ B
        exact (he.1 k a).symm ▸ hK k (e a) ha)
      (fun Z a ha => by
        change e (X.lieAction Z a) ∈ B
        exact (he.2 Z a).symm ▸ hLie Z (e a) ha)
    rcases hB with hBot | hTop
    · left
      apply Submodule.comap_injective_of_surjective e.surjective
      rw [hBot, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr e.injective]
    · right
      exact Submodule.comap_injective_of_surjective e.surjective hTop
  have hHU : H.IsUnitary := fun g a b => hUnitary g a.val b.val
  exact ⟨H, i, HilbertRepresentation.isIrreducible_of_harishChandra R hHU hY, hHU,
    hi, e, he⟩

end Langlands.RealReductive
