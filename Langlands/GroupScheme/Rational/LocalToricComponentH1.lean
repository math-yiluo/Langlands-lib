import Langlands.LocalField.FiniteGaloisCocyclesProof
import Langlands.GroupScheme.Rational.TorusTransporterWeylCocycle
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof
import Langlands.GroupScheme.IdentityComponentRationalGalois

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open GaloisPointComparison IdentityComponent

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  (Z : GroupScheme (Spec (CommRingCat.of F))) [Smooth Z.X.hom] [IsAffineHom Z.X.hom]

local notation "ZK" => baseChanged F K Z
local notation "π" => rationalComponentProjection ZK
local notation "ρ" => rationalComponentGaloisAction F K Z
local notation "j" => rationalPoints.map
  (CategoryTheory.Functor.map (GroupScheme.baseChange (baseMap F K)) (identityComponentι Z))

local notation "gal" => rationalConjugate F K Z
local notation "T" => identityComponent Z
local notation "galT" => rationalConjugate F K T

namespace ToricComponentH1

/-- Projecting cocycles onto the component quotient gives only finitely many functions. -/
theorem finite_component_cocycles [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [IsAlgClosure F K] :
    (Set.range (fun c : {c // IsFiniteGaloisCocycle F K Z c} =>
      fun σ => π (c.val σ))).Finite := by
  have ha : ∃ L : IntermediateField F K, FiniteDimensional F L ∧
      ∀ σ ∈ L.fixingSubgroup, ρ σ = 1 := by
    choose r hr using rationalComponentProjection_surjective ZK
    obtain ⟨L, hL, h⟩ := exists_finite_fixing_rationalPoints F K (G := Z) r
    refine ⟨L, hL, fun σ hσ => ?_⟩
    apply MulEquiv.ext
    intro w
    change rationalComponentConjugate F K Z σ w = w
    rw [← hr w, rationalComponentConjugate_projection, h σ hσ]
  apply (Langlands.LocalField.finiteGaloisCocycles F K _ ρ ha).subset
  rintro _ ⟨⟨c, hc, L, hL, hfix⟩, rfl⟩
  refine ⟨fun σ τ => ?_, L, hL, fun σ hσ => ?_⟩
  · change π (c (σ * τ)) = π (c σ) * rationalComponentConjugate F K Z σ (π (c τ))
    rw [hc, map_mul, rationalComponentConjugate_projection]
  · change π (c σ) = 1
    rw [hfix σ hσ, map_one]

/-- A point with trivial component belongs to the base change of the neutral subgroup. -/
theorem exists_neutral_of_component_one (z : rationalPoints ZK) (hz : π z = 1) :
    ∃ y, j y = z := by
  have hz' : z ∈ (π).ker := hz
  rw [ker_rationalComponentProjection] at hz'
  obtain ⟨y, rfl⟩ := (mem_rationalIdentitySubgroup _ _).mp hz'
  refine ⟨y ≫ (baseChangeIso Z (algebraMap F K)).inv.hom.hom, ?_⟩
  rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, baseChangeIso_inv_comp]

/-- With the same projected cocycle, the difference lifts to a cocycle in the
identity component. -/
theorem component_cocycle_difference [IsCommMonObj Z.X]
    (c d : (K ≃ₐ[F] K) → rationalPoints ZK)
    (hc : IsFiniteGaloisCocycle F K Z c) (hd : IsFiniteGaloisCocycle F K Z d)
    (he : ∀ σ, π (c σ) = π (d σ)) :
    ∃ r, IsFiniteGaloisCocycle F K T r ∧ ∀ σ, j (r σ) = c σ / d σ := by
  have : IsCommMonObj (ZK).X := inferInstance
  have hj : Function.Injective j := by
    let i := (GroupScheme.baseChange (baseMap F K)).map (identityComponentι Z)
    have : Mono i.hom.hom.left := inferInstanceAs
      (Mono ((GroupScheme.baseChange (baseMap F K)).map (identityComponentι Z)).hom.hom.left)
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    exact fun _ _ h => (cancel_mono i.hom.hom).mp h
  choose r hr using fun σ => exists_neutral_of_component_one F K Z (c σ / d σ)
    (by rw [map_div, he, div_self'])
  refine ⟨r, ⟨?_, ?_⟩, hr⟩
  · intro σ τ
    have hn : j (galT σ (r τ)) = gal σ (j (r τ)) :=
      (rationalConjugate_naturality F K (identityComponentι Z) σ (r τ)).symm
    apply hj
    rw [map_mul, hn, hr, hr, hr, hc.1, hd.1, map_div, div_mul_div_comm]
  · obtain ⟨L, hL, h⟩ := hc.2
    obtain ⟨M, hM, k⟩ := hd.2
    refine ⟨L ⊔ M, inferInstance, fun σ hσ => hj ?_⟩
    rw [hr, h σ (IntermediateField.fixingSubgroup_antitone le_sup_left hσ),
      k σ (IntermediateField.fixingSubgroup_antitone le_sup_right hσ), div_self', map_one]

/-- Multiply a cocycle with values in the full group by a neutral cocycle. -/
theorem component_cocycle_product [IsCommMonObj Z.X]
    {c : (K ≃ₐ[F] K) → rationalPoints ZK} (hc : IsFiniteGaloisCocycle F K Z c)
    {r : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K T)}
    (hr : IsFiniteGaloisCocycle F K T r) :
    IsFiniteGaloisCocycle F K Z (fun σ => j (r σ) * c σ) := by
  have : IsCommMonObj (ZK).X := inferInstance
  constructor
  · intro σ τ
    have hn : j (galT σ (r τ)) = gal σ (j (r τ)) :=
      (rationalConjugate_naturality F K (identityComponentι Z) σ (r τ)).symm
    dsimp only
    rw [hc.1, hr.1, map_mul, hn, map_mul, mul_mul_mul_comm]
  · obtain ⟨L, hL, h⟩ := hc.2
    obtain ⟨M, hM, k⟩ := hr.2
    refine ⟨L ⊔ M, inferInstance, fun σ hσ => ?_⟩
    dsimp only
    rw [h σ (IntermediateField.fixingSubgroup_antitone le_sup_left hσ),
      k σ (IntermediateField.fixingSubgroup_antitone le_sup_right hσ), map_one, one_mul]

end ToricComponentH1

open ToricComponentH1

/-- A smooth affine commutative group with toric neutral component has finite
first cohomology over a characteristic-zero nonarchimedean local field. -/
theorem localToricComponentH1Finiteness [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [IsAlgClosure F K]
    (hZ : IsCommMonObj Z.X) (hT : IsTorus T) : HasFiniteGaloisH1 F K Z := by
  classical
  have : IsCommMonObj (ZK).X := inferInstance
  let q := fun c : {c // IsFiniteGaloisCocycle F K Z c} => fun σ => π (c.val σ)
  let D := Set.range q
  let : Fintype D := (finite_component_cocycles F K Z).fintype
  choose d hd using fun a : D => a.property
  obtain ⟨n, r, hr, cover⟩ := localTorusH1Finiteness F K T hT
  let e := Fintype.equivFin (D × Fin n)
  let rep (a : D × Fin n) (σ : K ≃ₐ[F] K) := j (r a.2 σ) * (d a.1).val σ
  refine ⟨_, fun i => rep (e.symm i), fun i =>
    component_cocycle_product F K Z (d (e.symm i).1).property (hr (e.symm i).2), ?_⟩
  intro c hc
  let a : D := ⟨q ⟨c, hc⟩, Set.mem_range_self _⟩
  obtain ⟨b, hb, hdiff⟩ := component_cocycle_difference F K Z c (d a).val hc (d a).property
    (fun σ => congrFun (hd a).symm σ)
  obtain ⟨i, t, ht⟩ := cover b hb
  refine ⟨e (a, i), j t, fun σ => ?_⟩
  simp only [e.symm_apply_apply]
  change c σ = (j t)⁻¹ * (j (r i σ) * (d a).val σ) * gal σ (j t)
  have hn : j (galT σ t) = gal σ (j t) :=
    (rationalConjugate_naturality F K (identityComponentι Z) σ t).symm
  have h := hdiff σ
  rw [ht, map_mul, map_mul, map_inv, hn] at h
  rw [div_eq_iff_eq_mul.mp h.symm]
  ac_rfl

end Langlands.GroupScheme
