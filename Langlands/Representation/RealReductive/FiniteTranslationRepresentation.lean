import Langlands.Representation.RealReductive.NilradicalCoefficientSpace
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth

/-! # Finite-dimensional spaces of functions stable under left translation -/

noncomputable section

open Module

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

section Translation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A space `E` of complex functions on `G` whose members are continuous and which is stable
under the left translations `f ↦ f(g⁻¹ ·)`. -/
structure IsTranslationSpace (E : Submodule ℂ (G → ℂ)) : Prop where
  translate_mem : ∀ (g : G) {f : G → ℂ}, f ∈ E → funLeftTranslate g f ∈ E
  continuous : ∀ {f : G → ℂ}, f ∈ E → Continuous f

/-- The coordinates of a finite-dimensional space of functions in its chosen basis. -/
def finCoord (E : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ E] :
    E ≃ₗ[ℂ] (Fin (finrank ℂ E) → ℂ) :=
  (Module.finBasis ℂ E).equivFun

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The coordinate map is continuous for the topology of pointwise convergence on `E`. -/
theorem continuous_finCoord (E : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ E] :
    Continuous (finCoord E) :=
  LinearMap.continuous_of_finiteDimensional (finCoord E).toLinearMap

namespace IsTranslationSpace

variable {E : Submodule ℂ (G → ℂ)} [FiniteDimensional ℂ E] (hE : IsTranslationSpace E)

/-- Left translation by `g`, as an endomorphism of `E`. -/
def op (g : G) : E →ₗ[ℂ] E :=
  (funLeftTranslate g).toLinearMap.restrict fun _ hf => hE.translate_mem g hf

omit [IsTopologicalGroup G] [FiniteDimensional ℂ E] in
@[simp]
theorem coe_op_apply (g : G) (f : E) : ((hE.op g f : E) : G → ℂ) = funLeftTranslate g f :=
  rfl

omit [IsTopologicalGroup G] [FiniteDimensional ℂ E] in
theorem op_mul (g h : G) (f : E) : hE.op (g * h) f = hE.op g (hE.op h f) :=
  Subtype.ext (funLeftTranslate_mul g h f).symm

omit [IsTopologicalGroup G] [FiniteDimensional ℂ E] in
theorem op_one (f : E) : hE.op 1 f = f :=
  Subtype.ext (funLeftTranslate_one (f : G → ℂ))

omit [FiniteDimensional ℂ E] in
/-- The translates of a member of `E` depend continuously on the group element. -/
theorem continuous_op_apply (f : E) : Continuous fun g : G => hE.op g f := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun x => ?_
  exact (hE.continuous f.2).comp (continuous_inv.mul continuous_const)

/-- **The left translation representation in coordinates**: the action of `G` on `E`,
transported to `ℂⁿ` by `finCoord E`. -/
def action : G →* ((Fin (finrank ℂ E) → ℂ) →L[ℂ] (Fin (finrank ℂ E) → ℂ)) where
  toFun g := LinearMap.toContinuousLinearMap
    ((finCoord E).toLinearMap ∘ₗ hE.op g ∘ₗ (finCoord E).symm.toLinearMap)
  map_one' := by
    ext v : 1
    simp [op_one]
  map_mul' g h := by
    ext v : 1
    simp [op_mul]

omit [IsTopologicalGroup G] in
theorem action_apply (g : G) (v : Fin (finrank ℂ E) → ℂ) :
    hE.action g v = finCoord E (hE.op g ((finCoord E).symm v)) :=
  rfl

omit [IsTopologicalGroup G] in
/-- The function with coordinates `hE.action g v` is the left translate by `g` of the function
with coordinates `v`. -/
theorem coe_finCoord_symm_action (g : G) (v : Fin (finrank ℂ E) → ℂ) :
    (((finCoord E).symm (hE.action g v) : E) : G → ℂ) =
      funLeftTranslate g ((finCoord E).symm v : G → ℂ) := by
  rw [action_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- The action map `G × ℂⁿ → ℂⁿ` is jointly continuous. -/
theorem isJointlyContinuous_action : IsJointlyContinuous hE.action := by
  have h1 : ∀ v, Continuous fun g : G => hE.action g v := fun v =>
    (continuous_finCoord E).comp (hE.continuous_op_apply _)
  have hsum : (fun p : G × (Fin (finrank ℂ E) → ℂ) => hE.action p.1 p.2) = fun p =>
      ∑ i, p.2 i • hE.action p.1 (Pi.basisFun ℂ (Fin (finrank ℂ E)) i) := by
    funext p
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin (finrank ℂ E))).sum_repr p.2]
    simp only [map_sum, map_smul, Pi.basisFun_repr]
  rw [IsJointlyContinuous, hsum]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp continuous_snd).smul ((h1 _).comp continuous_fst)

omit [IsTopologicalGroup G] in
theorem restrictScalars_fin_eq (n : ℕ) :
    (Module.restrictScalars ℝ ℂ (Fin n → ℂ) : Module ℝ (Fin n → ℂ)) = Pi.module _ _ _ := by
  refine Module.ext' _ _ fun r f => ?_
  funext i
  change (r : ℂ) * f i = r • f i
  rw [Complex.real_smul]

/-- **The left translation representation on `E` as a Fréchet representation** on `ℂⁿ`,
`n = dim E`. -/
def frechetRep : FrechetRepresentation.{v, 0} G where
  Space := Fin (finrank ℂ E) → ℂ
  locallyConvexSpace := by
    rw [restrictScalars_fin_eq]
    exact NormedSpace.toLocallyConvexSpace
  action := hE.action
  continuous_action := hE.isJointlyContinuous_action

theorem frechetRep_action : hE.frechetRep.action = hE.action :=
  rfl

/-! ### The Harish-Chandra module structure -/

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] (R : RealReductiveGroup 𝔸 G)

theorem finiteDimensional_space : FiniteDimensional ℂ hE.frechetRep.Space :=
  inferInstanceAs (FiniteDimensional ℂ (Fin (finrank ℂ E) → ℂ))

/-- A representation on a finite-dimensional space is admissible. -/
theorem isAdmissibleLC : IsAdmissibleLC hE.frechetRep.action R.maximalCompact := by
  have := hE.finiteDimensional_space
  intro d τ _
  infer_instance

/-- Every vector of the finite-dimensional representation is smooth and `K`-finite. -/
theorem harishChandraSpace_eq_top : harishChandraSpace R hE.frechetRep = ⊤ := by
  have := hE.finiteDimensional_space
  rw [eq_top_iff]
  intro v _
  have hK : v ∈ Langlands.Archimedean.kFiniteVectors hE.frechetRep.linearRepresentation
      R.maximalCompact :=
    (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ v).2 inferInstance
  exact ⟨hK, kFiniteVectors_le_smoothVectorsFrechet R _ (hE.isAdmissibleLC R) hK⟩

theorem mem_smoothVectorsFrechet (v : hE.frechetRep.Space) :
    v ∈ smoothVectorsFrechet R hE.frechetRep := by
  have h : v ∈ harishChandraSpace R hE.frechetRep := by
    rw [hE.harishChandraSpace_eq_top R]
    exact Submodule.mem_top
  exact h.2

/-- The Harish-Chandra space is all of `ℂⁿ`. -/
def topEquiv : harishChandraSpace R hE.frechetRep ≃ₗ[ℂ] hE.frechetRep.Space :=
  LinearEquiv.ofTop _ (hE.harishChandraSpace_eq_top R)

/-- The action of `K` on `ℂⁿ` by restriction of the translation representation. -/
def compactRep : Representation ℂ R.maximalCompact (Fin (finrank ℂ E) → ℂ) :=
  hE.frechetRep.linearRepresentation.comp R.maximalCompact.subtype

theorem compactRep_apply (k : R.maximalCompact) (v : Fin (finrank ℂ E) → ℂ) :
    hE.compactRep R k v = hE.action k v :=
  rfl

/-- The action of `𝔤_ℂ` on `ℂⁿ`: the action `harishChandraLieAction` on the Harish-Chandra space
of the translation representation, transported along `topEquiv`. -/
def lieRep : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (Fin (finrank ℂ E) → ℂ) :=
  ((hE.topEquiv R).lieConj : Module.End ℂ (harishChandraSpace R hE.frechetRep) ≃ₗ⁅ℂ⁆
    Module.End ℂ hE.frechetRep.Space).toLieHom.comp
    (harishChandraLieAction R hE.frechetRep)

/-- On `1 ⊗ X` the action of `𝔤_ℂ` is the derivative along `X`. -/
theorem lieRep_one_tmul (X : R.lieAlgebra) (v : Fin (finrank ℂ E) → ℂ) :
    hE.lieRep R ((1 : ℂ) ⊗ₜ[ℝ] X) v = lieDerivativeFrechet R hE.frechetRep X v := by
  change (hE.topEquiv R) (harishChandraLieAction R hE.frechetRep ((1 : ℂ) ⊗ₜ X)
    ((hE.topEquiv R).symm v)) = _
  rw [harishChandraLieAction_tmul, one_smul]
  rfl

/-- Every vector has its derivative along `X`, the action of `1 ⊗ X`. -/
theorem hasLieDerivativeFrechet_lieRep (X : R.lieAlgebra) (v : Fin (finrank ℂ E) → ℂ) :
    HasLieDerivativeFrechet R hE.frechetRep X v (hE.lieRep R ((1 : ℂ) ⊗ₜ[ℝ] X) v) := by
  rw [hE.lieRep_one_tmul R]
  exact ((hE.mem_smoothVectorsFrechet R v) []).1 X

end IsTranslationSpace

end Translation

end Langlands.RealReductive
