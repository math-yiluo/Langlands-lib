import Langlands.Representation.RealReductive.ZuckermanInvariantPairing
import Langlands.Representation.RealReductive.ZuckermanCompactIntertwiners
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.Archimedean.GKModuleTransport
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors

/-! # Testing the integrated exterior pairing on cyclic compact modules -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair FiniteVectors

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ExteriorPairing

open CochainFamily

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {π : L →ₗ⁅ℂ⁆ Module.End ℂ M}
  {ν : L →ₗ⁅ℂ⁆ Module.End ℂ N} {s : LieSubalgebra ℂ L} {q r : ℕ}
  (P : ExteriorPairing π s) (T : N →ₗ[ℂ] M) (hT : ∀ X v, π X (T v) = T (ν X v))

/-- Pull back the coefficient form along a Lie intertwiner. -/
def pullback : ExteriorPairing ν s where
  σ := P.σ
  bracket := P.bracket
  stable := P.stable
  B := {
    toFun x := (P.B (T x)).comp T
    map_add' x y := LinearMap.ext fun z => by simp
    map_smul' c x := LinearMap.ext fun z => by simp }
  skew X x y := by
    change P.B (T (ν X x)) (T y) = -P.B (T x) (T (ν (P.σ X) y))
    rw [← hT, ← hT, P.skew]
  args := P.args
  good := P.good

theorem pairing_pullback (x : relativeLieAlgebraCohomology ν s q)
    (y : relativeLieAlgebraCohomology ν s r) :
    (P.pullback T hT).pairing q r x y =
      P.pairing q r (onCohomology s q T hT x) (onCohomology s r T hT y) := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries ν s q).mkQ_surjective x
  obtain ⟨w, rfl⟩ := (relativeCoboundaries ν s r).mkQ_surjective y
  have e := exteriorPair_post P.σ (P.pullback T hT).B P.B T T (fun _ _ => rfl) P.args
    (homogeneous q z.val) (homogeneous r w.val)
  rw [post_homogeneous, post_homogeneous] at e
  exact e.symm

end ExteriorPairing

theorem MultiplicityData.equiv_eval {K E M N L : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [LieRing L] [LieAlgebra ℂ L]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [FiniteDimensional ℂ L]
    {I : Type*} [LieRing I] [LieAlgebra ℂ I] {d : I →ₗ⁅ℂ⁆ Module.End ℂ M}
    {P : HarishChandraPair K I} {π : L →ₗ⁅ℂ⁆ Module.End ℂ M} {σ : Representation ℂ K M}
    {τ : Representation ℂ K E} {ν : L →ₗ⁅ℂ⁆ Module.End ℂ N}
    (D : MultiplicityData π σ τ ν) (s : LieSubalgebra ℂ L) (q : ℕ) (h : P.IsGKModule σ d)
    (x : relativeLieAlgebraCohomology ν s q) (e : E) :
    D.equiv s q h x e = onCohomology s q (D.eval e) (fun X => D.lie X e) x := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries ν s q).mkQ_surjective x
  rfl

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

private abbrev orbitModule (X : ModuleRep.{v,u,w} R.harishChandraPair) (x : X.Space) :
    ModuleRep.{v,u,w} R.compactPair := by
  let S := orbitSubrepresentation X.groupAction x
  have hS (Z : R.kAlgebra) (y : X.Space) (hy : y ∈ S.toSubmodule) :
      (X.lieAction.comp R.kAlgebra.incl) Z y ∈ S.toSubmodule :=
    orbitSpan_le X.groupAction y S hy
      (IsGKModule.lie_mem_orbitSpan R.harishChandraPair_isCompatible X.isGKModule Z.2 y)
  refine { Space := S.toSubmodule, groupAction := S.toRepresentation,
           lieAction := restrictLieAction (X.lieAction.comp R.kAlgebra.incl) S.toSubmodule hS,
           isGKModule := ?_ }
  let : Module.Finite ℂ S.toSubmodule := X.isGKModule.1 x
  refine ⟨fun y => ?_, fun y ℓ => ?_, fun γ Z hγ y ℓ => ?_, fun k Z y => ?_⟩
  · change Module.Finite ℂ (orbitSpan S.toRepresentation y)
    infer_instance
  · obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_extend
    rw [← hℓ']
    exact X.isGKModule.2.1 y ℓ'
  · obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_extend
    rw [← hℓ']
    exact X.isGKModule.2.2.1 γ (Z : R.complexLieAlgebra) hγ y ℓ'
  · exact Subtype.ext (X.isGKModule.2.2.2 k (Z : R.complexLieAlgebra) y)

/-- Every vector is the image of a cyclic vector in a finite compact module
in the universe used to define representative functions. -/
theorem exists_cyclic_compact (X : ModuleRep.{v,u,w} R.harishChandraPair) (x : X.Space) :
    ∃ E : ModuleRep.{v,u,u} R.compactPair, FiniteDimensional ℂ E.Space ∧
      ∃ (e : E.Space) (T : E.groupAction.IntertwiningMap X.groupAction),
        orbitSpan E.groupAction e = ⊤ ∧ T e = x := by
  let F := orbitModule X x
  let : FiniteDimensional ℂ F.Space := X.isGKModule.1 x
  let I := ULift.{u} (Fin (Module.finrank ℂ F.Space))
  let b : F.Space ≃ₗ[ℂ] (I → ℂ) := ((Module.finBasis ℂ F.Space).reindex Equiv.ulift.symm).equivFun
  let E : ModuleRep.{v,u,u} R.compactPair := {
    Space := I → ℂ
    groupAction := Langlands.Clifford.transportRep b F.groupAction
    lieAction := transportLie b F.lieAction
    isGKModule := isGKModule_transport R.compactPair F.isGKModule b }
  let p : F.Space →ₗ[ℂ] X.Space := (orbitSpan X.groupAction x).subtype
  let T : E.groupAction.IntertwiningMap X.groupAction :=
    ⟨p.comp b.symm.toLinearMap, fun k => LinearMap.ext fun y => by
      change p (b.symm (Langlands.Clifford.transportRep b F.groupAction k y)) = X.groupAction k (p (b.symm y))
      rw [transportRep_apply, LinearEquiv.symm_apply_apply]
      rfl⟩
  let e := b ⟨x, self_mem_orbitSpan X.groupAction x⟩
  have he : T e = x := by
    change p (b.symm (b _)) = x
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨E, inferInstanceAs (FiniteDimensional ℂ (I → ℂ)), e, T, ?_, he⟩
  apply eq_top_iff.mpr
  intro y _
  have hy : T y ∈ orbitSpan X.groupAction (T e) := by
    rw [he]
    exact (b.symm y).property
  rw [← map_orbitSpan T] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  have h : z = y := b.symm.injective (Subtype.ext hzy)
  exact h ▸ hz

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {s : LieSubalgebra ℂ R.kAlgebra}
  (P : ExteriorPairing (diagonal d) s) (E : ModuleRep.{v,u,u} R.compactPair)
  [FiniteDimensional ℂ E.Space] (e : E.Space) {q r : ℕ}

/-- The pairing on multiplicity cohomology evaluated at a compact vector. -/
def compactPairing : ExteriorPairing (homAction d E) s :=
  P.pullback ((coefficientData d E).eval e) (fun X => (coefficientData d E).lie X e)

theorem compactPairing_eq (x : relativeLieAlgebraCohomology (homAction d E) s q)
    (y : relativeLieAlgebraCohomology (homAction d E) s r) :
    (compactPairing P E e).pairing q r x y =
      P.pairing q r (compactIntertwinerEquiv d E s q x e) (compactIntertwinerEquiv d E s r y e) := by
  unfold compactPairing
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  exact (P.pairing_pullback ((coefficientData d E).eval e) (fun X => (coefficientData d E).lie X e) x y).trans
    (congrArg₂ (fun a b => P.pairing q r a b)
      ((coefficientData d E).equiv_eval s q (rightModule R V).isGKModule x e).symm
      ((coefficientData d E).equiv_eval s r (rightModule R V).isGKModule y e).symm)

theorem positive_of_compactPairing (c : ℂ)
    (h : ∀ (F : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ F.Space]
      (a : F.Space), orbitSpan F.groupAction a = ⊤ →
      ∀ z : relativeLieAlgebraCohomology (homAction d F) s q, z ≠ 0 →
        0 < (c * (compactPairing P F a).pairing q q z z).re)
    (x : space d s q) (hx : x ≠ 0) : 0 < (c * P.pairing q q x x).re := by
  obtain ⟨F, hF, a, T, ha, hT⟩ := exists_cyclic_compact (pairModule d s q) x
  obtain ⟨z, rfl⟩ := (compactIntertwinerEquiv d F s q).surjective T
  have hz : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hT
    exact hx hT.symm
  have hp := h F a ha z hz
  rw [compactPairing_eq, hT] at hp
  exact hp

end Langlands.RealReductive.Zuckerman
