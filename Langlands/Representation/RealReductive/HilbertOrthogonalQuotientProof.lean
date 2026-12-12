import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.HarishChandraQuotientProof
import Langlands.Representation.RealReductive.HilbertOrthogonalQuotientStatement

/-! # Exactness for the orthogonal realization of a Hilbert quotient -/

noncomputable section

open Langlands.Analysis.OperatorIdeals
open Langlands.FiniteVectors
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

theorem hilbertOrthogonalQuotient : HilbertOrthogonalQuotientStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R V S _ hS hadm
  obtain ⟨hQ, q, hq, hsurj, hk, hX⟩ :=
    harishChandraQuotient R V (V.orthogonalQuotient S hS) hadm Sᗮ.orthogonalProjectionOnto
      Sᗮ.subtypeL Sᗮ.orthogonalProjectionOnto_mem_subspace_eq_self
      (V.orthogonalQuotient_projection_intertwines S hS)
  refine ⟨hQ, q, hq, hsurj, ?_, hk, hX⟩
  ext x
  rw [LinearMap.mem_ker]
  have hzero (y : V.Space) : Sᗮ.orthogonalProjectionOnto y = 0 ↔ y ∈ S := by
    change y ∈ Sᗮ.orthogonalProjectionOnto.ker ↔ y ∈ S
    rw [V.orthogonalQuotient_projection_ker S]
  exact (show q x = 0 ↔ Sᗮ.orthogonalProjectionOnto x.val = 0 from
    ⟨fun h => (hq x).symm.trans (congrArg Subtype.val h),
      fun h => Subtype.ext ((hq x).trans h)⟩).trans (hzero x.val)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (V : HilbertRepresentation.{v, w} G)

/-- Taking the quotient by the closure of a Harish-Chandra submodule removes precisely that
submodule from the Harish-Chandra space. -/
theorem harishChandra_orthogonalQuotient_ker_closure
    (hadm : IsAdmissibleLC V.action R.maximalCompact)
    (U : Submodule ℂ (harishChandraSpace R V.toFrechet))
    (hK : ∀ k x, x ∈ U → harishChandraKAction R V.toFrechet k x ∈ U)
    (hX : ∀ X x, x ∈ U → harishChandraLieAction R V.toFrechet X x ∈ U) :
    let T : Submodule ℂ V.Space := U.map (harishChandraSpace R V.toFrechet).subtype
    let S := T.topologicalClosure
    letI : CompleteSpace S := T.isClosed_topologicalClosure.completeSpace_coe
    let hS := topologicalClosure_map_invariant hadm (isHarishChandraModuleOf_harishChandra R
      V.toFrechet) U hK hX
    let Q := V.orthogonalQuotient S hS
    IsAdmissibleLC Q.action R.maximalCompact ∧
      ∃ q : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R Q.toFrechet,
        (∀ x, (q x).val = Sᗮ.orthogonalProjectionOnto x.val) ∧ Function.Surjective q ∧
        LinearMap.ker q = U ∧
        (∀ k x, q (harishChandraKAction R V.toFrechet k x) =
          harishChandraKAction R Q.toFrechet k (q x)) ∧
        (∀ X x, q (harishChandraLieAction R V.toFrechet X x) =
          harishChandraLieAction R Q.toFrechet X (q x)) := by
  dsimp only
  let T : Submodule ℂ V.Space := U.map (harishChandraSpace R V.toFrechet).subtype
  let S := T.topologicalClosure
  let : CompleteSpace S := T.isClosed_topologicalClosure.completeSpace_coe
  have hHC := isHarishChandraModuleOf_harishChandra R V.toFrechet
  have hS := topologicalClosure_map_invariant hadm hHC U hK hX
  obtain ⟨hQ, q, hq, hsurj, hker, hk, hXq⟩ := hilbertOrthogonalQuotient R V S hS hadm
  exact ⟨hQ, q, hq, hsurj, hker.trans (topologicalClosure_map_comap_eq hadm hHC U hK), hk, hXq⟩

section InvariantSubspace

variable (S : Submodule ℂ V.Space) [CompleteSpace S]
  (hS : ∀ g x, x ∈ S → V.action g x ∈ S)

/-- Inclusion of a closed invariant subspace identifies its Harish-Chandra module with the
intersection of that subspace and the original Harish-Chandra module. -/
theorem harishChandraInvariantSubspace
    (hadm : IsAdmissibleLC V.action R.maximalCompact) :
    let P := V.invariantSubspace S hS
    ∃ j : harishChandraSpace R P.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet,
      (∀ x, (j x).val = (x.val : S).val) ∧ Function.Injective j ∧
      j.range = S.comap (harishChandraSpace R V.toFrechet).subtype ∧
      (∀ k x, j (harishChandraKAction R P.toFrechet k x) =
        harishChandraKAction R V.toFrechet k (j x)) ∧
      (∀ X x, j (harishChandraLieAction R P.toFrechet X x) =
        harishChandraLieAction R V.toFrechet X (j x)) := by
  let P := V.invariantSubspace S hS
  have hT (g : G) (x : P.toFrechet.Space) :
      S.subtypeL (P.toFrechet.action g x) = V.toFrechet.action g (S.subtypeL x) := rfl
  let j := harishChandraMapOfIntertwiner R (π := P.toFrechet) (σ := V.toFrechet) S.subtypeL hT
  refine ⟨j, fun _ => rfl, ?_, ?_,
    harishChandraMapOfIntertwiner_k R (π := P.toFrechet) (σ := V.toFrechet) S.subtypeL hT,
    harishChandraMapOfIntertwiner_lie R (π := P.toFrechet) (σ := V.toFrechet) S.subtypeL hT⟩
  · intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : harishChandraSpace R V.toFrechet => z.val) he))
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (x.val : S).property
    · intro hy
      let x : S := ⟨y.val, hy⟩
      have hP := V.isAdmissibleLC_invariantSubspace S hS R.maximalCompact hadm
      let Tk : Representation.IntertwiningMap
          (P.toFrechet.linearRepresentation.comp R.maximalCompact.subtype)
          (V.toFrechet.linearRepresentation.comp R.maximalCompact.subtype) :=
        ⟨S.subtypeL.toLinearMap, fun k => LinearMap.ext (hT k)⟩
      have hFin : IsFiniteVector
          (P.toFrechet.linearRepresentation.comp R.maximalCompact.subtype) x :=
        (isFiniteVector_map_iff Tk (fun _ _ h => Subtype.ext h) x).mp
          (HarishChandraSpace.kFinite y.property)
      have hx : (x : P.toFrechet.Space) ∈ harishChandraSpace R P.toFrechet :=
        (harishChandraSpace_eq_kFiniteVectors R P.toFrechet hP).symm ▸ hFin
      exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

end InvariantSubspace

section Twists

variable (S : Submodule ℂ V.Space) [CompleteSpace S]
  (hS : ∀ g x, x ∈ S → V.action g x ∈ S) (θ : G →* G)
  (I : V.Space →L[ℂ] V.Space)
  (hI : ∀ g x, I (V.action g x) = V.action (θ g) (I x))
  (hI2 : ∀ x, I (I x) = x)
  (hIS : ∀ x, x ∈ S → I x ∈ S)

omit [IsTopologicalGroup G] in
include hI hI2 hIS in
/-- A subspace-preserving involutive twist restricts to an involutive twist on the subspace. -/
theorem invariantSubspace_compression_twist :
    let P := V.invariantSubspace S hS
    let IS := orthogonalCompression S I
    (∀ g x, IS (P.action g x) = P.action (θ g) (IS x)) ∧ (∀ x, IS (IS x) = x) := by
  have hmem (x : S) : (orthogonalCompression S I x : V.Space) = I x :=
    subtype_orthogonalCompression_apply S I (fun y => hIS y y.property) x
  refine ⟨fun g (x : S) => Subtype.ext ?_, fun (x : S) => Subtype.ext ?_⟩
  · exact (hmem ((V.invariantSubspace S hS).action g x)).trans
      ((hI g x).trans (congrArg (V.action (θ g)) (hmem x).symm))
  · exact (hmem (orthogonalCompression S I x)).trans
      ((congrArg I (hmem x)).trans (hI2 x))

omit [IsTopologicalGroup G] in
include hI hI2 hIS in
/-- Compression of a subspace-preserving involutive twist gives the quotient twist. -/
theorem orthogonalQuotient_compression_twist :
    let Q := V.orthogonalQuotient S hS
    let IQ := orthogonalCompression Sᗮ I
    (∀ g x, IQ (Q.action g x) = Q.action (θ g) (IQ x)) ∧ (∀ x, IQ (IQ x) = x) := by
  let p := Sᗮ.orthogonalProjectionOnto
  have hq := V.orthogonalQuotient_projection_intertwines S hS
  have hp := orthogonalProjectionOnto_comp_eq_compression S I (fun y => hIS y y.property)
  refine ⟨fun g (x : Sᗮ) => ?_, fun (x : Sᗮ) => ?_⟩
  · change orthogonalCompression Sᗮ I (p (V.action g x)) =
      (V.orthogonalQuotient S hS).action (θ g) (p (I x))
    rw [← hp, hI, hq]
  · change orthogonalCompression Sᗮ I (p (I x)) = x
    rw [← hp, hI2]
    exact Sᗮ.orthogonalProjectionOnto_mem_subspace_eq_self x

end Twists

end Langlands.RealReductive
