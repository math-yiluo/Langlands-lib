import Langlands.Endoscopy.Weighted.DiagramInversions

/-! # Restricted roots indexed by root-field embeddings -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

/-- Indivisibility is tested in the restricted system, including its multipliable roots. -/
def DiagramIndivisible (C : DiagramAmbient P H G) (r : Module.Dual ℤ G.Y) : Prop :=
  ∃ α, ¬DiagramHasHalfRoot C α ∧ diagramRestriction C α = r

namespace DiagramRootChart
variable (R) {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]

/-- The restricted root transformed by a splitting-field automorphism. -/
def translated (i : R.Index) (σ : Gal(K/F)) : Module.Dual ℤ G.Y :=
  (diagramRestriction C (R.orbit i).α).comp (R.act σ⁻¹)

def embedding (i : R.Index) (Ω : Type) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower F K Ω] (σ : Gal(K/F)) : R.rootField i →ₐ[F] Ω :=
  (IsScalarTower.toAlgHom F K Ω).comp (σ.toAlgHom.comp (R.rootField i).val)

theorem translated_mul (i : R.Index) (σ τ : Gal(K/F)) (y : G.Y) :
    R.translated i (σ * τ) y = R.translated i τ (R.act σ⁻¹ y) := by
  simp only [translated, LinearMap.comp_apply, mul_inv_rev, map_mul, Module.End.mul_apply]

theorem translated_index {i j : R.Index} {σ τ : Gal(K/F)}
    (h : R.translated i σ = R.translated j τ) : i = j := by
  refine (Quotient.out_eq (s := R.rel) i).symm.trans
    ((Quotient.sound ?_).trans (Quotient.out_eq (s := R.rel) j))
  refine ⟨σ⁻¹ * τ, fun y => ?_⟩
  have he := LinearMap.congr_fun h (R.act τ y)
  simp only [translated, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one] at he
  exact he

variable [FiniteDimensional F K]

theorem embedding_eq_iff (i : R.Index) (Ω : Type) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower F K Ω] (σ τ : Gal(K/F)) :
    R.embedding i Ω σ = R.embedding i Ω τ ↔ R.translated i σ = R.translated i τ := by
  have hs : σ⁻¹ * τ ∈ (R.rootField i).fixingSubgroup ↔
      R.translated i σ = R.translated i τ := by
    rw [rootField, torusCharacterField, IntermediateField.fixingSubgroup_fixedField,
      R.mem_stabilizer_iff]
    constructor
    · intro h
      have he : R.translated i (σ⁻¹ * τ) = diagramRestriction C (R.orbit i).α := LinearMap.ext h
      have hc (y) := R.translated_mul i σ (σ⁻¹ * τ) y
      rw [mul_inv_cancel_left, he] at hc
      exact LinearMap.ext fun y => (hc y).symm
    · intro h y
      change R.translated i (σ⁻¹ * τ) y = _
      rw [translated_mul, ← h, inv_inv]
      simp only [translated, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel, map_one]
      rfl
  rw [← hs, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have he : algebraMap K Ω (σ x) = algebraMap K Ω (τ x) := DFunLike.congr_fun h ⟨x,hx⟩
    exact σ.symm_apply_eq.mpr ((algebraMap K Ω).injective he).symm
  · intro h
    exact AlgHom.ext fun x => congrArg (algebraMap K Ω) (σ.symm_apply_eq.mp (h x x.property)).symm

variable [Normal F K] [Normal F Ω]

omit [FiniteDimensional F K] in
theorem exists_embedding (i : R.Index) (j : R.rootField i →ₐ[F] Ω) :
    ∃ σ, R.embedding i Ω σ = j := by
  obtain ⟨σ,rfl⟩ := exists_move j
  refine ⟨σ.restrictNormal K, AlgHom.ext fun x => ?_⟩
  change algebraMap K Ω (σ.restrictNormal K (x : K)) = σ (algebraMap (R.rootField i) Ω x)
  rw [AlgEquiv.restrictNormal_commutes, IsScalarTower.algebraMap_apply (R.rootField i) K Ω]
  rfl

/-- The restricted root attached to a place, independent of the chosen lift. -/
def placeRoot (k : R.Place Ω) : Module.Dual ℤ G.Y :=
  R.translated k.1 (R.exists_embedding k.1 k.2).choose

theorem placeRoot_embedding (i : R.Index) (Ω : Type) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower F K Ω] [Normal F Ω] (σ : Gal(K/F)) :
    R.placeRoot (Ω := Ω) ⟨i,R.embedding i Ω σ⟩ = R.translated i σ :=
  (R.embedding_eq_iff i Ω _ _).mp (R.exists_embedding i (R.embedding i Ω σ)).choose_spec

theorem placeRoot_injective : Function.Injective (R.placeRoot (Ω := Ω)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  obtain ⟨σ,rfl⟩ := R.exists_embedding i j
  obtain ⟨τ,rfl⟩ := R.exists_embedding k l
  rw [placeRoot_embedding, placeRoot_embedding] at h
  obtain rfl := R.translated_index h
  exact congrArg (Sigma.mk i) ((R.embedding_eq_iff i Ω σ τ).mpr h)

theorem placeRoot_move (σ : Gal(Ω/F)) (k : R.Place Ω) (y : G.Y) :
    R.placeRoot (Ω := Ω) ⟨k.1,σ.toAlgHom.comp k.2⟩ y =
      R.placeRoot k (R.act (σ.restrictNormal K)⁻¹ y) := by
  obtain ⟨i,j⟩ := k
  obtain ⟨τ,rfl⟩ := R.exists_embedding i j
  have he : σ.toAlgHom.comp (R.embedding i Ω τ) = R.embedding i Ω (σ.restrictNormal K * τ) :=
    AlgHom.ext fun x => (AlgEquiv.restrictNormal_commutes σ K (τ x)).symm
  simp only [he, placeRoot_embedding, translated_mul]

theorem placeRoot_opp (i : R.Index) (h : R.Symmetric i) (j : R.rootField i →ₐ[F] Ω) :
    R.placeRoot (Ω := Ω) ⟨i,j.comp h.reverses.involution.toAlgHom⟩ =
      -R.placeRoot (Ω := Ω) ⟨i,j⟩ := by
  obtain ⟨σ,rfl⟩ := R.exists_embedding i j
  change R.placeRoot (Ω := Ω) ⟨i,R.embedding i Ω (σ * h.choose⁻¹)⟩ = _
  rw [placeRoot_embedding, placeRoot_embedding]
  refine LinearMap.ext fun y => ?_
  rw [translated_mul]
  exact h.reverses _

/-- Closure of the restricted system under the action in the torus chart. -/
def PreservesRestrictions : Prop :=
  ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y

theorem placeRoot_indivisible (ha : R.PreservesRestrictions) (k : R.Place Ω) :
    DiagramIndivisible C (R.placeRoot k) := by
  obtain ⟨i,j⟩ := k
  obtain ⟨σ,rfl⟩ := R.exists_embedding i j
  rw [placeRoot_embedding]
  obtain ⟨α,hα⟩ := ha σ⁻¹ (R.orbit i).α
  refine ⟨α, ?_, LinearMap.ext fun y => (hα y).symm⟩
  rintro ⟨β,hβ⟩
  change ∀ y, diagramRestriction C α y = 2 * diagramRestriction C β y at hβ
  obtain ⟨δ,hδ⟩ := ha σ β
  apply (R.orbit i).indivisible
  refine ⟨δ,fun y => ?_⟩
  have he := hα (R.act σ y)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, hβ, hδ] at he
  exact he

theorem exists_placeRoot (Ω : Type) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower F K Ω] [Normal F Ω] {r : Module.Dual ℤ G.Y} (hr : DiagramIndivisible C r) :
    ∃ k : R.Place Ω, R.placeRoot k = r := by
  obtain ⟨α,hα,rfl⟩ := hr
  obtain ⟨i,⟨σ,hσ⟩,_⟩ := R.existsUnique_orbit α hα
  refine ⟨⟨i,R.embedding i Ω σ⁻¹⟩,?_⟩
  rw [placeRoot_embedding, translated, inv_inv]
  exact LinearMap.ext hσ

/-- Root-field places give every indivisible restricted root exactly once. -/
def placeEquiv (Ω : Type) [Field Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
    [Normal F Ω] (ha : R.PreservesRestrictions) :
    R.Place Ω ≃ {r // DiagramIndivisible C r} :=
  Equiv.ofBijective (fun k => ⟨R.placeRoot k,R.placeRoot_indivisible ha k⟩) (by
    constructor
    · exact fun _ _ h => R.placeRoot_injective (congrArg Subtype.val h)
    · rintro ⟨r,hr⟩
      obtain ⟨k,hk⟩ := R.exists_placeRoot Ω hr
      exact ⟨k,Subtype.ext hk⟩)

end DiagramRootChart
end Langlands.Endoscopy.Weighted
