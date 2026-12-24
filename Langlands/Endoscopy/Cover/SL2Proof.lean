import Langlands.Endoscopy.Cover.SL2
import Langlands.Endoscopy.Cover.TorusProof
import Langlands.Endoscopy.Cover.EndoscopicSL2Proof

/-! # Computation of the elliptic SL₂ cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open GroupScheme EllipticSL2 Data.SL2EllipticTorus LocalDuality Parameter
open scoped Classical _root_.CategoryTheory.MonObj

section Scalar

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
  [IsSepClosure F K] {d : F} [Fact (¬ IsSquare d)]
  (τ : Extension d →ₐ[F] K)

local notation "Γ" => K ≃ₐ[F] K
local notation "ρ" => torusAction F K (schemeTorus d)
local notation "Y" => cocharacterLattice (TorusPointsTensorGalois.baseChanged F K (schemeTorus d))
local notation "eτ" => dualCoordinate F (Extension d) K (QuadraticAlgebra.finrank_eq_two d 0) τ

private theorem scalar_action (s : Γ) (z : DualPoints Y) :
    eτ (dualAct ρ s z) = if s.toAlgHom.comp τ = τ then eτ z else (eτ z)⁻¹ := by
  let q := ContinuousMonoidHom.id (K ≃ₐ[F] K)
  have hi := (weilStabilizer_index τ q denseRange_id).trans (QuadraticAlgebra.finrank_eq_two d 0)
  have h := dualEmbedding_action F (Extension d) K (QuadraticAlgebra.finrank_eq_two d 0) τ
    (weilStabilizer τ q) hi q.toMonoidHom (mem_weilStabilizer τ q) s z
  change torus (eτ (dualAct ρ s z)) = weylHom _ hi s * torus (eτ z) * (weylHom _ hi s)⁻¹ at h
  rw [weylHom_apply, mem_weilStabilizer] at h
  have he : torus (eτ (dualAct ρ s z)) =
      torus (if s.toAlgHom.comp τ = τ then eτ z else (eτ z)⁻¹) := by
    rw [h]
    change (if s.toAlgHom.comp τ = τ then 1 else weyl) * torus (eτ z) *
      (if s.toAlgHom.comp τ = τ then 1 else weyl)⁻¹ = _
    split <;> simp [weyl_conj_torus]
  exact Units.ext (congrArg (fun g : ComplexGL 3 => g.val 0 0) he)

private theorem scalar_iff (g : (Γ) × (Γ) → DualPoints Y) :
    g ∈ cocycleSubgroup ρ ↔ IsQuadraticCocycle τ (fun p => eτ (g p)) := by
  have eqn (s r u : Γ) :
      g (s,r) * g (s*r,u) = dualAct ρ s (g (r,u)) * g (s,r*u) ↔
        eτ (g (s,r)) * eτ (g (s*r,u)) =
          (if s.toAlgHom.comp τ = τ then eτ (g (r,u)) else (eτ (g (r,u)))⁻¹) * eτ (g (s,r*u)) := by
    rw [← (eτ).injective.eq_iff, map_mul, map_mul, scalar_action]
  constructor
  · rintro ⟨hc, hl, hr, he⟩
    refine ⟨hc.comp (eτ), fun s => (congrArg (eτ) (hl s)).trans (map_one (eτ)),
      fun s => (congrArg (eτ) (hr s)).trans (map_one (eτ)), ?_⟩
    intro s r u
    exact (eqn s r u).mp (MonoidHom.ext fun x => he s r u x.toAdd)
  · rintro ⟨hc, hl, hr, he⟩
    refine ⟨?_, fun s => (eτ).injective ((hl s).trans (map_one (eτ)).symm),
      fun s => (eτ).injective ((hr s).trans (map_one (eτ)).symm), ?_⟩
    · simpa only [Function.comp_def, MulEquiv.symm_apply_apply] using hc.comp (eτ).symm
    · intro s r u m
      exact DFunLike.congr_fun ((eqn s r u).mpr (he s r u)) (.ofAdd m)

/-- Evaluation at the chosen generator determines the entire two-cocycle. -/
theorem scalarCocycle_injective : Function.Injective (scalarCocycle τ) := by
  intro t t' h
  apply (TwoCocycle.rep ρ).injective
  exact Subtype.ext (funext fun p => (eτ).injective (congrFun h p))

/-- The image consists of normalized locally constant scalar cocycles for the quadratic action. -/
theorem scalarCocycle_range (f : (Γ) × (Γ) → ℂˣ) :
    f ∈ (scalarCocycle τ).range ↔ IsQuadraticCocycle τ f := by
  constructor
  · rintro ⟨t, rfl⟩
    exact (scalar_iff τ _).mp ((TwoCocycle.rep ρ t).property)
  · intro hf
    have h := scalar_iff τ (fun p => (eτ).symm (f p))
    simp only [MulEquiv.apply_symm_apply] at h
    exact ⟨(TwoCocycle.rep ρ).symm ⟨_, h.mpr hf⟩, funext fun p => (eτ).apply_symm_apply (f p)⟩

end Scalar

section Matrix

attribute [local instance] evaluationTopology dualWeilTopology

/-- Remove the trivial factor set, preserving the evaluation topology. -/
private def untwist {Γ M : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    (ρ : Representation ℤ Γ M) : TorusLGroup (1 : TwoCocycle ρ) ≃ₜ*
      DualPoints M ⋊[latticeDualAction ρ (MonoidHom.id Γ)] Γ where
  toFun x := ⟨x.left, x.right⟩
  invFun x := ⟨x.left, x.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change x.left * (x.right • y.left) * 1 = x.left * (x.right • y.left)
      exact mul_one _
    · rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom

end Matrix

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

section Points

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d)

/-- The complex-sign splitting with the matrix topology on the torus. -/
def splitCoordinates : rootCover d ≃ₜ* Torus d × rootsOfUnity 2 ℂ where
  toMulEquiv := coverCoordinates hl
  continuous_toFun := by
    have h : Continuous (fun x => (coverCoordinates hl x).1) := by
      simp_rw [coordinates_fst]
      exact rootProjection_continuous d
    exact h.prodMk ((liftSign_continuous hl).subtype_mk fun x => (coverCoordinates hl x).2.property)
  continuous_invFun := by
    change Continuous (fun p => (coverCoordinates hl).symm p)
    simp_rw [coordinates_inv]
    have hi : Continuous (coverInclusion hl) := continuous_of_discreteTopology
    exact ((rootSection_continuous d).comp continuous_fst).mul (hi.comp continuous_snd)

/-- A character on the torus, multiplied by the sign on the lift. -/
def splitCharacters : (Torus d →ₜ* ℂˣ) ≃ GenuineCharacter (coverInclusion hl) where
  toFun θ := ⟨⟨θ.toMonoidHom.comp (rootProjection d) * liftSign hl,
    (θ.continuous.comp (rootProjection_continuous d)).mul (liftSign_continuous hl)⟩, by
      intro a
      change θ (rootProjection d (coverInclusion hl a)) * liftSign hl (coverInclusion hl a) = a.val
      rw [projection_inclusion, map_one, one_mul, sign_inclusion]⟩
  invFun ψ := ⟨ψ.val.toMonoidHom.comp (rootSection d), ψ.val.continuous.comp (rootSection_continuous d)⟩
  left_inv θ := by
    apply ContinuousMonoidHom.ext
    intro z
    change θ (rootProjection d (rootSection d z)) * liftSign hl (rootSection d z) = θ z
    rw [rootProjection_section, liftSign_section, mul_one]
  right_inv ψ := by
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro x
    have h := coordinates_inv hl (coverCoordinates hl x)
    rw [MulEquiv.symm_apply_apply, coordinates_fst] at h
    change ψ.val (rootSection d (rootProjection d x)) * liftSign hl x = ψ.val x
    exact (congrArg (ψ.val) h |>.trans (map_mul ψ.val _ _) |>.trans
      (congrArg (ψ.val (rootSection d (rootProjection d x)) * ·) (ψ.property _))).symm

end Points

attribute [local instance] evaluationTopology dualWeilTopology

/-- The elliptic cover, its characters and its pinned map to the matrix L-group. -/
theorem sl2 : SL2Statement := by
  intro F K _ _ _ _ _ _ _ d _ τ h₂ q D T hT ρ
  refine ⟨scalarCocycle_injective τ, scalarCocycle_range τ, ?_, ?_, corootWord_eq,
    ⟨orbitEquiv d, fun _ => rfl⟩, fun hl => ⟨⟨splitCoordinates hl, fun _ => rfl,
      coordinates_section hl⟩, ⟨splitCharacters hl, fun _ _ => rfl⟩⟩⟩
  · let f := torusKernelMap F K T hT
    let e := MulEquiv.ofBijective f (torusCover.{0,0} F K T hT).1
    let h := e.toEquiv.toHomeomorphOfContinuousClosed f.continuous f.continuous.isClosedMap
    exact ⟨{ e with continuous_toFun := f.continuous, continuous_invFun := h.symm.continuous },
      fun _ => rfl⟩
  · have hi := (weilStabilizer_index τ q denseRange_id).trans h₂
    obtain ⟨b,hb⟩ := (orbit F K d τ _ q denseRange_id).2.2.2.1
    let j := normOneLHomeo F (Extension d) K h₂ τ (weilStabilizer τ q) hi q.toMonoidHom
      (mem_weilStabilizer τ q) (weilStabilizer_isOpen τ q)
    refine ⟨b, (untwist ρ).trans j, fun x => ?_⟩
    change (torus (dualCoordinate F (Extension d) K h₂ τ (AnalyticDual.character ρ x.left)) *
      weylHom (weilStabilizer τ q) hi x.right, x.right) = _
    rw [hb, mem_weilStabilizer]
    rfl

end Langlands.Endoscopy.Cover.EndoscopicSL2
