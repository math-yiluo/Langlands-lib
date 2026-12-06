import Langlands.Cohomology.Profinite.Dimension.Procyclic
import Langlands.Shimura.PEL.HarrisKottwitzDualCentreHasseKernel
import Langlands.Shimura.PEL.HarrisKottwitzTorusObstruction

/-! # The signed permutation action on the dual torus of a unitary field -/

noncomputable section

open NumberField IntermediateField
open scoped Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

variable {K P : Type} [Field K] [Field P]
  (F : IntermediateField K (AlgebraicClosure K)) [Normal K F]
  [Algebra F P] [Algebra K P]

local notation "Kbar" => AlgebraicClosure K
local notation "Γ" => (Kbar ≃ₐ[K] Kbar)
local notation "Emb" => (P →ₐ[F] Kbar)
local notation "T" => (Emb → ℂˣ)
local notation "res" => AlgEquiv.restrictNormalHom F

variable (lift : (F ≃ₐ[K] F) →* (P ≃ₐ[K] P))
  (hlift : ∀ (s : F ≃ₐ[K] F) (x : F),
    lift s (algebraMap F P x) = algebraMap F P (s x))

private def translateEmbedding (g : Γ) (θ : Emb) : Emb where
  toRingHom := g.toRingHom.comp (θ.toRingHom.comp (lift (res g⁻¹)).toRingHom)
  commutes' x := by
    change g (θ (lift (res g⁻¹) (algebraMap F P x))) = algebraMap F Kbar x
    rw [hlift, θ.commutes]
    change g (algebraMap F Kbar ((g⁻¹).restrictNormal F x)) = algebraMap F Kbar x
    rw [AlgEquiv.restrictNormal_commutes g⁻¹ F x]
    exact g.apply_symm_apply _

private theorem translateEmbedding_one (θ : Emb) : translateEmbedding F lift hlift 1 θ = θ := by
  ext x
  change (1 : Γ) (θ (lift (res ((1 : Γ)⁻¹)) x)) = θ x
  simp

private theorem translateEmbedding_mul (g h : Γ) (θ : Emb) :
    translateEmbedding F lift hlift (g * h) θ =
      translateEmbedding F lift hlift g (translateEmbedding F lift hlift h θ) := by
  ext x
  change (g * h) (θ (lift (res ((g * h)⁻¹)) x)) =
    g (h (θ (lift (res h⁻¹) (lift (res g⁻¹) x))))
  rw [mul_inv_rev, map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply]

private theorem quadraticAction_mul_apply {G : Type} [Group G]
    (ε : G →* Multiplicative (ZMod 2)) (g h : G) (z : ℂˣ) :
    quadraticAction ε (g * h) z = quadraticAction ε g (quadraticAction ε h z) := by
  apply (Additive.ofMul (α := ℂˣ)).injective
  let R := (quadraticCentreRep (B := ℂˣ) ε).ρ
  let z₀ : Additive ℂˣ := Additive.ofMul z
  have hcomp : R (g * h) z₀ = R g (R h z₀) := DFunLike.congr_fun (map_mul R g h) z₀
  have hact : R h z₀ = Additive.ofMul (α := ℂˣ) (quadraticAction ε h z) :=
    quadraticCentreRep_apply (B := ℂˣ) ε h z
  exact (quadraticCentreRep_apply (B := ℂˣ) ε (g * h) z).symm.trans
    (hcomp.trans ((congrArg (fun w : Additive ℂˣ => R g w) hact).trans
      (quadraticCentreRep_apply (B := ℂˣ) ε g (quadraticAction ε h z))))

variable (εF : (F ≃ₐ[K] F) →* Multiplicative (ZMod 2))

private def translateTorus (g : Γ) (t : T) : T :=
  fun θ => quadraticAction (εF.comp res) g (t (translateEmbedding F lift hlift g⁻¹ θ))

private theorem translateTorus_one (t : T) : translateTorus F lift hlift εF 1 t = t := by
  funext θ
  simp [translateTorus, quadraticAction, translateEmbedding_one]

private theorem translateTorus_mul_group (g h : Γ) (t : T) :
    translateTorus F lift hlift εF (g * h) t =
      translateTorus F lift hlift εF g (translateTorus F lift hlift εF h t) := by
  funext θ
  simp only [translateTorus, quadraticAction_mul_apply, mul_inv_rev, translateEmbedding_mul]

/-- In the split dual torus of a unitary field, permute the embedding
coordinates and apply the quadratic action to their values. -/
def dualTorusFieldAction : Γ →* MulAut T where
  toFun g :=
    { toFun := translateTorus F lift hlift εF g
      invFun := translateTorus F lift hlift εF g⁻¹
      left_inv := fun t => by
        rw [← translateTorus_mul_group, inv_mul_cancel, translateTorus_one]
      right_inv := fun t => by
        rw [← translateTorus_mul_group, mul_inv_cancel, translateTorus_one]
      map_mul' := fun t u => by
        funext θ
        by_cases hg : εF (res g) = 1 <;> simp [translateTorus, quadraticAction, hg, mul_comm] }
  map_one' := by
    ext t : 1
    exact translateTorus_one F lift hlift εF t
  map_mul' g h := by
    ext t : 1
    exact translateTorus_mul_group F lift hlift εF g h t

local notation "scalars" => dualTorusScalar (F := F) (P := P) (Ω := Kbar)

theorem dualTorusFieldAction_scalar (g : Γ) (z : ℂˣ) :
    dualTorusFieldAction F lift hlift εF g (scalars z) =
      scalars (quadraticAction (εF.comp res) g z) := rfl

private theorem restrictNormalHom_restrictScalars (g : Kbar ≃ₐ[F] Kbar) :
    res (g.restrictScalars K) = 1 := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap F Kbar).injective
  change algebraMap F Kbar ((g.restrictScalars K).restrictNormal F x) = algebraMap F Kbar x
  rw [AlgEquiv.restrictNormal_commutes]
  exact g.commutes x

theorem dualTorusFieldAction_restrictScalars (g : Kbar ≃ₐ[F] Kbar) (t : T) (θ : Emb) :
    dualTorusFieldAction F lift hlift εF (g.restrictScalars K) t θ =
      t (g.symm.toAlgHom.comp θ) := by
  have hg : (εF.comp res) (g.restrictScalars K) = 1 := by
    rw [MonoidHom.comp_apply, restrictNormalHom_restrictScalars, map_one]
  change quadraticAction (εF.comp res) (g.restrictScalars K)
    (t (translateEmbedding F lift hlift (g.restrictScalars K)⁻¹ θ)) = _
  rw [quadraticAction, ite_eq_left hg]
  congr 1
  ext x
  change (g.restrictScalars K)⁻¹ (θ (lift (res ((g.restrictScalars K)⁻¹)⁻¹) x)) = g.symm (θ x)
  rw [inv_inv, restrictNormalHom_restrictScalars, map_one, AlgEquiv.one_apply]
  rfl

variable [NumberField K]

/-- A finite Galois field containing the images of the embeddings and the
quadratic field bounds the action on the split dual torus. -/
theorem isLocallyConstant_dualTorusFieldAction
    (L : FiniteGaloisIntermediateField K Kbar) (hFL : F ≤ L.toIntermediateField)
    (hEmb : ∀ (θ : Emb) (x : P), θ x ∈ L.toIntermediateField) (t : T) :
    IsLocallyConstant fun g => dualTorusFieldAction F lift hlift εF g t := by
  let U := L.fixingSubgroup
  have hU : IsOpen (U : Set Γ) := (InfiniteGalois.isOpen_iff_finite L.toIntermediateField).mpr
    inferInstance
  have hFix (g : Γ) (hg : g ∈ U) : dualTorusFieldAction F lift hlift εF g t = t := by
    have hgF : res g = 1 := by
      apply AlgEquiv.ext
      intro x
      apply (algebraMap F Kbar).injective
      change algebraMap F Kbar (g.restrictNormal F x) = algebraMap F Kbar x
      rw [AlgEquiv.restrictNormal_commutes]
      exact (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg x (hFL x.property)
    have hgε : (εF.comp res) g = 1 := by rw [MonoidHom.comp_apply, hgF, map_one]
    funext θ
    change quadraticAction (εF.comp res) g (t (translateEmbedding F lift hlift g⁻¹ θ)) = t θ
    rw [quadraticAction, ite_eq_left hgε]
    congr 1
    ext x
    change g⁻¹ (θ (lift (res (g⁻¹)⁻¹) x)) = θ x
    rw [inv_inv, hgF, map_one, AlgEquiv.one_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff _ g⁻¹).mp (U.inv_mem hg) _ (hEmb θ x)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hopen : IsOpen ((fun h : Γ => g⁻¹ * h) ⁻¹' (U : Set Γ)) :=
    hU.preimage (continuous_const.mul continuous_id)
  have hg : g ∈ (fun h : Γ => g⁻¹ * h) ⁻¹' (U : Set Γ) := by
    change g⁻¹ * g ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem
  filter_upwards [hopen.mem_nhds hg] with h hh
  have hEq := hFix (g⁻¹ * h) hh
  calc
    dualTorusFieldAction F lift hlift εF h t =
        dualTorusFieldAction F lift hlift εF (g * (g⁻¹ * h)) t := by rw [mul_inv_cancel_left]
    _ = dualTorusFieldAction F lift hlift εF g t := by rw [map_mul, MulAut.mul_apply, hEq]

section FiniteField

variable [IsScalarTower K F P] [FiniteDimensional K P]

omit [Normal K F] in
private theorem exists_finiteGalois_bound (η : Emb) :
    ∃ L : FiniteGaloisIntermediateField K Kbar,
      F ≤ L.toIntermediateField ∧ ∀ (θ : Emb) (x : P), θ x ∈ L.toIntermediateField := by
  let ηK := η.restrictScalars K
  let S : IntermediateField K Kbar := ηK.fieldRange
  let : FiniteDimensional K S := FiniteDimensional.of_injective
    ηK.equivFieldRange.symm.toLinearMap ηK.equivFieldRange.symm.injective
  let L : FiniteGaloisIntermediateField K Kbar :=
    { toIntermediateField := normalClosure K S Kbar
      finiteDimensional := normalClosure.is_finiteDimensional K S Kbar
      isGalois := IsGalois.normalClosure K S Kbar }
  have hSL : S ≤ L.toIntermediateField := IntermediateField.le_normalClosure S
  refine ⟨L, ?_, fun θ x => ?_⟩
  · intro y hy
    apply hSL
    exact ⟨algebraMap F P ⟨y, hy⟩, η.commutes ⟨y, hy⟩⟩
  · let : Algebra P Kbar := ηK.toRingHom.toAlgebra
    let : IsScalarTower K P Kbar := IsScalarTower.of_algebraMap_eq fun y => (ηK.commutes y).symm
    let : Algebra.IsAlgebraic P Kbar := Algebra.IsAlgebraic.tower_top (K := K) P
    obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (E := Kbar) (θ.restrictScalars K)
    have hfx : f (η x) = θ x := DFunLike.congr_fun hf x
    have hL : (f.comp L.toIntermediateField.val).fieldRange = L.toIntermediateField :=
      (f.comp L.toIntermediateField.val).fieldRange_of_normal
    rw [← hfx, ← hL]
    exact ⟨⟨η x, hSL ⟨x, rfl⟩⟩, rfl⟩

/-- For the signed permutation model of a unitary field torus, a locally
liftable fixed class modulo scalars is trivial. -/
theorem mem_range_dualTorusScalar_of_isLocallyLiftableFieldAction
    [FiniteDimensional K F] [FiniteDimensional F P] [Algebra.IsSeparable F P]
    (η : Emb) {t : T}
    (ht : IsLocallyLiftableDualTorusClass F (dualTorusFieldAction F lift hlift εF) t) :
    t ∈ Set.range scalars := by
  obtain ⟨L, hFL, hEmb⟩ := exists_finiteGalois_bound F η
  have hres : IsLocallyConstant ⇑res :=
    Langlands.MonoidHom.isLocallyConstant_of_isOpen_ker res (by
      rw [IntermediateField.restrictNormalHom_ker]
      exact (InfiniteGalois.isOpen_iff_finite F).mpr inferInstance)
  exact mem_range_dualTorusScalar_of_isLocallyLiftable F η (εF.comp res) (hres.comp εF)
    (dualTorusFieldAction F lift hlift εF)
    (isLocallyConstant_dualTorusFieldAction F lift hlift εF L hFL hEmb)
    (dualTorusFieldAction_scalar F lift hlift εF)
    (dualTorusFieldAction_restrictScalars F lift hlift εF) ht

end FiniteField

end Langlands.Shimura.KottwitzGlobal
