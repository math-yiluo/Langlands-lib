import Langlands.Representation.RealReductive.SmoothInduction
import Langlands.Representation.FiniteVectors

/-! # The common smooth compact carrier of normalized induction -/

noncomputable section

namespace Langlands.Archimedean

open Langlands.RealReductive

universe uA uG uCover uV

variable {𝔸 : Type uA} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {Gcov : Type uCover} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
  (p : Gcov →* G) (P : ParabolicPair R)
  {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))

/-- Restrict a normalized smooth induced section to the lifted maximal compact. -/
def inducedCompactRestriction (ν : P.ComplexDual) :
    P.inducedSmooth p σ ν →ₗ[ℂ] (R.coverMaximalCompact p → V) where
  toFun F k := F.val (k : Gcov)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Compact restrictions of the smooth normalized induction at parameter zero. Using full
induced sections imposes smoothness in the coefficient directions for Hilbert inducing data. -/
def InducedFamilyCompactPicture : Type max uCover uV :=
  LinearMap.range (inducedCompactRestriction p P σ 0)

instance : AddCommGroup (InducedFamilyCompactPicture p P σ) :=
  inferInstanceAs (AddCommGroup (LinearMap.range (inducedCompactRestriction p P σ 0)))

instance : Module ℂ (InducedFamilyCompactPicture p P σ) :=
  inferInstanceAs (Module ℂ (LinearMap.range (inducedCompactRestriction p P σ 0)))

/-- The compact function underlying a vector of the common carrier. -/
def InducedFamilyCompactPicture.toFun (v : InducedFamilyCompactPicture p P σ) :
    R.coverMaximalCompact p → V :=
  (show LinearMap.range (inducedCompactRestriction p P σ 0) from v).val

instance : CoeFun (InducedFamilyCompactPicture p P σ) (fun _ => R.coverMaximalCompact p → V) :=
  ⟨InducedFamilyCompactPicture.toFun p P σ⟩

/-- The topology of uniform convergence on the lifted maximal compact of all words in full
Lie algebra directions, transported by the zero-parameter compact restriction. -/
instance : TopologicalSpace (InducedFamilyCompactPicture p P σ) :=
  letI : TopologicalSpace ↥(P.inducedSmooth p σ 0) :=
    ⨅ w : List R.lieAlgebra, TopologicalSpace.induced
      (fun F : P.inducedSmooth p σ 0 => UniformFun.ofFun (fun k : R.coverMaximalCompact p =>
        RealReductive.iteratedRightDerivative (R.coverOneParameter p) w F.val (k : Gcov)))
      inferInstance
  TopologicalSpace.coinduced (inducedCompactRestriction p P σ 0).rangeRestrict inferInstance

private theorem leftTranslate_mem_inducedSmooth (ν : P.ComplexDual) (a : Gcov)
    (F : P.inducedSmooth p σ ν) :
    (fun g => F.val (a⁻¹ * g)) ∈ P.inducedSmooth p σ ν := by
  obtain ⟨⟨D, hD, hcont, hderiv⟩, hcov⟩ := F.property
  refine ⟨⟨fun w g => D w (a⁻¹ * g), ?_, ?_, ?_⟩, ?_⟩
  · simp [hD]
  · exact fun w => (hcont w).comp (continuous_const.mul continuous_id)
  · intro X w g
    simpa only [mul_assoc] using hderiv X w (a⁻¹ * g)
  · intro g m X n
    simpa only [mul_assoc] using hcov (a⁻¹ * g) m X n

/-- The parameter-independent compact group action by left translation on compact restrictions. -/
def inducedFamilyCompactAction :
    Representation ℂ (R.coverMaximalCompact p) (InducedFamilyCompactPicture p P σ) where
  toFun k :=
    { toFun := fun v =>
        ⟨fun x => v (k⁻¹ * x), by
          obtain ⟨F, hF⟩ := v.property
          refine ⟨⟨_, leftTranslate_mem_inducedSmooth p P σ 0 (k : Gcov) F⟩, ?_⟩
          exact congrArg (fun f : R.coverMaximalCompact p → V => fun x => f (k⁻¹ * x)) hF⟩
      map_add' v w := Subtype.ext rfl
      map_smul' c v := Subtype.ext rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change v ((1 : R.coverMaximalCompact p)⁻¹ * x) = v x
    simp
  map_mul' k l := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change v ((k * l)⁻¹ * x) = v (l⁻¹ * (k⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

/-- The compact-finite submodule in the common smooth compact picture. -/
def inducedFamilyKFinite : Submodule ℂ (InducedFamilyCompactPicture p P σ) :=
  (FiniteVectors.subrepresentation (inducedFamilyCompactAction p P σ)).toSubmodule

/-- Compact translation preserves the compact-finite submodule. -/
def inducedFamilyKFiniteAction :
    Representation ℂ (R.coverMaximalCompact p) (inducedFamilyKFinite p P σ) :=
  FiniteVectors.representation (inducedFamilyCompactAction p P σ)

/-- A normalized induced section at `ν` realizes `v` if its compact restriction is `v`. -/
def RealizesInducedFamilyVector {ν : P.ComplexDual} (F : P.inducedSmooth p σ ν)
    (v : InducedFamilyCompactPicture p P σ) : Prop :=
  inducedCompactRestriction p P σ ν F = v.toFun p P σ

/-- The compact subgroup of the inducing group, namely `K̃ ∩ M̃` inside `M̃`. -/
def inducingCompact : Subgroup (P.coverM p) :=
  (R.coverMaximalCompact p).comap (P.coverM p).subtype

/-- A minimal parabolic pair has maximal abelian split part in the noncompact Lie directions. -/
def IsMinimalParabolicPair : Prop :=
  ∀ X : R.lieAlgebra, R.dagger (X : 𝔸) = X →
    (∀ Y ∈ P.splitPart, (X : 𝔸) * Y = Y * (X : 𝔸)) → (X : 𝔸) ∈ P.splitPart

end Langlands.Archimedean
