import Langlands.Endoscopy.Weighted.UniformOuterSupport
import Langlands.Endoscopy.Weighted.TwistRecurrence
import Langlands.Endoscopy.Weighted.TwistLinearization
import Langlands.Endoscopy.Weighted.SemisimpleRecovery
import Langlands.Endoscopy.Weighted.TwistRecurrenceProof
import Langlands.Endoscopy.Weighted.TwistLinearizationProof
import Langlands.Endoscopy.Weighted.SemisimpleRecoveryProof
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.GroupScheme.Rational.SplitComponentLeviPoints
import Langlands.BaseChange.WeylDiscriminantTopology

/-! # Uniform support modulo the neutral centralizer from a proper linear chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Endoscopy.Weighted.Unramified

universe u

/-- If the identity lies in the closure of the conjugacy class of `u`, then `τ u - 1` is
nilpotent for every continuous matrix representation `τ`: the coefficients of the
characteristic polynomial of `τ g - 1` are continuous and conjugation invariant. -/
theorem isNilpotent_sub_one_of_one_mem_closure {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [T2Space F] {m : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    (τ : H →* (Matrix (Fin m) (Fin m) F)ˣ) (hτ : Continuous fun g => (τ g).val) (u : H)
    (hu : 1 ∈ closure (Set.range fun g : H => g⁻¹ * u * g)) :
    IsNilpotent ((τ u).val - 1) := by
  have hc : ∀ k, Continuous fun g : H => ((τ g).val - 1).charpoly.coeff k := fun k =>
    (Langlands.BaseChange.continuous_matrix_charpoly_coeff k).comp (hτ.sub continuous_const)
  have hconst : ∀ k, ((τ (1 : H)).val - 1).charpoly.coeff k =
      ((τ u).val - 1).charpoly.coeff k := by
    intro k
    have hcl : IsClosed {g : H | ((τ g).val - 1).charpoly.coeff k =
        ((τ u).val - 1).charpoly.coeff k} :=
      isClosed_eq (hc k) continuous_const
    have hsub : Set.range (fun g : H => g⁻¹ * u * g) ⊆ {g : H | ((τ g).val - 1).charpoly.coeff k =
        ((τ u).val - 1).charpoly.coeff k} := by
      rintro _ ⟨g, rfl⟩
      change ((τ (g⁻¹ * u * g)).val - 1).charpoly.coeff k = ((τ u).val - 1).charpoly.coeff k
      have h : (τ (g⁻¹ * u * g)).val - 1 = ((τ g).val)⁻¹ * ((τ u).val - 1) * (τ g).val := by
        rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
          mul_sub, sub_mul, mul_one, ← Matrix.coe_units_inv, Units.inv_mul]
      rw [h, Matrix.charpoly_units_conj']
    exact hcl.closure_subset_iff.mpr hsub hu
  have hchar : ((τ u).val - 1).charpoly = Polynomial.X ^ m := by
    ext k
    rw [← hconst k, map_one, Units.val_one, sub_self, Matrix.charpoly_zero, Fintype.card_fin]
  refine ⟨m, ?_⟩
  have h := Matrix.aeval_self_charpoly ((τ u).val - 1)
  rwa [hchar, map_pow, Polynomial.aeval_X] at h

section Chart

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- In the rational chart, `Int(s)θ` is `g ↦ s θ(g) s⁻¹`. -/
theorem mapEquiv_adjointAt_apply (θ : G ≅ G) (s g : rationalPoints G) :
    rationalPoints.mapEquiv (adjointAt θ s) g = s * rationalPoints.mapEquiv θ g * s⁻¹ := by
  change g ≫ (θ ≪≫ G.innerIso s).hom.hom.hom = s * (g ≫ θ.hom.hom.hom) * s⁻¹
  rw [Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]

/-- Twisted conjugation in the rational chart. -/
theorem rationalTwist_conj_eq (θ : G ≅ G) (g x : rationalPoints G) :
    (rationalTwist θ).conj g x = g⁻¹ * x * rationalPoints.mapEquiv θ g :=
  rfl

end Chart

/-- `UniformOuterSupportStatement` follows from the separable recurrence, the proper linear
realization of the twist and the uniform bound for a proper equivariant chart. -/
theorem uniformOuterSupport_of (hrec : TwistRecurrenceStatement.{u})
    (hlin : TwistLinearizationStatement.{u,u}) (hbound : CentralizerBoundStatement.{u,u,u,u}) :
    UniformOuterSupportStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ θ s m hG hθ u hu hcl K hK
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement.{u} F G inferInstance inferInstance
  have hρe : IsClosedEmbedding ρ.rationalMatrix := ρ.isClosedEmbedding_rationalMatrix hρ
  obtain ⟨q, hqm, hqs, hq0, hq1, hqrec⟩ := hrec F G θ s hG hθ m.semisimple N ρ
  have hσc : Continuous (rationalPoints.mapEquiv (adjointAt θ s)) :=
    continuous_rationalPoints_map (adjointAt θ s).hom
  obtain ⟨M, hM, τ, S, hτ, hS, hτS⟩ :=
    hlin F (rationalPoints.mapEquiv (adjointAt θ s)) N ρ.rationalMatrix q hσc hρe hqm hqs hq0
      hq1 hqrec
  have : NeZero M := ⟨hM.ne'⟩
  let : IsModuleTopology F (Matrix (Fin M) (Fin M) F) :=
    inferInstanceAs (IsModuleTopology F (Fin M → Fin M → F))
  let i : rationalPoints G → Matrix (Fin M) (Fin M) F := fun x => (τ (x * s⁻¹)).val * S.val
  have hσ := mapEquiv_adjointAt_apply θ s
  have hσv : ∀ v ∈ (rationalTwist θ).centralizer s,
      rationalPoints.mapEquiv (adjointAt θ s) v = v := by
    intro v hv
    have hv' : v⁻¹ * s * rationalPoints.mapEquiv θ v = s := hv
    rw [hσ]
    calc s * rationalPoints.mapEquiv θ v * s⁻¹
        = v * (v⁻¹ * s * rationalPoints.mapEquiv θ v) * s⁻¹ := by group
      _ = v := by rw [hv']; group
  have hSτ : ∀ g, S * τ g = τ (rationalPoints.mapEquiv (adjointAt θ s) g) * S := by
    intro g
    rw [hτS]
    group
  have hST : ∀ v ∈ (rationalTwist θ).centralizer s, Commute S.val (τ v).val := by
    intro v hv
    change S.val * (τ v).val = (τ v).val * S.val
    rw [← Units.val_mul, hSτ, hσv v hv, Units.val_mul]
  have his : i s = S.val := by
    simp only [i, mul_inv_cancel, map_one, Units.val_one, one_mul]
  have hivs : ∀ v, i (v * s) = (τ v).val * S.val := by
    intro v
    simp only [i, mul_inv_cancel_right]
  have hcomm : ∀ v ∈ (rationalTwist θ).centralizer s, Commute (i s) (i (v * s)) := by
    intro v hv
    rw [his, hivs]
    exact (hST v hv).mul_right (Commute.refl _)
  have hi : IsProperMap i := by
    let e : Matrix (Fin M) (Fin M) F ≃ₜ Matrix (Fin M) (Fin M) F :=
      { toFun := fun X => X * S.val
        invFun := fun X => X * (S⁻¹).val
        left_inv := fun X => by simp [mul_assoc]
        right_inv := fun X => by simp [mul_assoc]
        continuous_toFun := continuous_id.mul continuous_const
        continuous_invFun := continuous_id.mul continuous_const }
    have h1 : IsProperMap (fun x : rationalPoints G => x * s⁻¹) :=
      (Homeomorph.mulRight s⁻¹).isProperMap
    exact e.isProperMap.comp (hτ.comp h1)
  have hconj : ∀ g x, i ((rationalTwist θ).conj g x) = ((τ g)⁻¹).val * i x * (τ g).val := by
    intro g x
    have key : τ (g⁻¹ * x * rationalPoints.mapEquiv θ g * s⁻¹) * S =
        (τ g)⁻¹ * (τ (x * s⁻¹) * S) * τ g := by
      calc τ (g⁻¹ * x * rationalPoints.mapEquiv θ g * s⁻¹) * S
          = τ (g⁻¹ * (x * s⁻¹) * rationalPoints.mapEquiv (adjointAt θ s) g) * S := by
            rw [hσ]
            congr 2
            group
        _ = (τ g)⁻¹ * τ (x * s⁻¹) * (τ (rationalPoints.mapEquiv (adjointAt θ s) g) * S) := by
            rw [map_mul, map_mul, map_inv]
            group
        _ = (τ g)⁻¹ * (τ (x * s⁻¹) * S) * τ g := by
            rw [← hSτ]
            group
    change (τ (g⁻¹ * x * rationalPoints.mapEquiv θ g * s⁻¹)).val * S.val =
      ((τ g)⁻¹).val * ((τ (x * s⁻¹)).val * S.val) * (τ g).val
    rw [← Units.val_mul, key]
    simp only [Units.val_mul]
  have hsemi : (Algebra.lmul F (Matrix (Fin M) (Fin M) F) (i s)).IsSemisimple := by
    rw [his]
    exact hS
  have hnil : IsNilpotent (i (u * s) - i s) := by
    have hu1 := isNilpotent_sub_one_of_one_mem_closure τ hτ.continuous u hcl
    rw [his, hivs, ← sub_one_mul]
    exact Commute.isNilpotent_mul_right
      (((hST u hu).symm).sub_left (Commute.one_left _)) hu1
  have hle := (schemeCentralizer G θ s m.Z m.i m.represents).2.1
  have horb := semisimpleOrbitProper G hG θ hθ s m hle
  obtain ⟨T, hT, hev⟩ := hbound F (Matrix (Fin M) (Fin M) F) (rationalTwist θ) s (u * s) hle i τ
    horb hi hconj hsemi (hcomm u hu) hnil K hK
  refine ⟨T, hT, ?_⟩
  have ht : Tendsto (fun v : rationalPoints G => v * s) (𝓝 u) (𝓝 (u * s)) :=
    (continuous_id.mul continuous_const).tendsto u
  filter_upwards [ht.eventually hev] with v hv hvc g hg
  exact hv (hcomm v hvc) g hg


/-- **Uniform support modulo the neutral centralizer** (MW II.1.5): the statement
`UniformOuterSupportStatement` holds, by `uniformOuterSupport_of` applied to the
separable recurrence `twistRecurrence`, the linearization `twistLinearization` and the
centralizer bound `centralizerBound`. -/
theorem uniformOuterSupport : UniformOuterSupportStatement.{u} :=
  uniformOuterSupport_of twistRecurrence twistLinearization.{u,u} centralizerBound

end Langlands.Endoscopy.Weighted.Unramified
