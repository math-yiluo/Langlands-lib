import Langlands.Stabilization.Ordinary.Local.TorusCoordinateRegularity
import Langlands.Stabilization.Ordinary.Local.TorusCoordinatesProof

/-! # Contraction commutes with the embeddings at all places -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.Global.IdeleDensity
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.CompletionPadic
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v z

namespace TorusNorm

private theorem contract_map {R : Type u} [CommRing R] {G : Type u} [Group G]
    {D M N : Rep.{u} R G} (f : M ⟶ N) (φ : D.V →ₗ[R] R) (a : (M ⊗ D).V) :
    contract N (D := D) φ ((f ⊗ₘ 𝟙 D).hom a) = f.hom (contract M (D := D) φ a) := by
  refine TensorProduct.inductionOn (R := R) (M := M.V) (N := D.V)
    (motive := fun z => contract N (D := D) φ ((f ⊗ₘ 𝟙 D).hom z) =
      f.hom (contract M (D := D) φ z)) a ?_ ?_
  · intro m d
    rw [show (f ⊗ₘ 𝟙 D).hom (TensorProduct.tmul R (M := M.V) (N := D.V) m d) = _ from
      Representation.IntertwiningMap.tensor_apply f.hom (Rep.Hom.hom (𝟙 D)) m d,
      contract_tmul, contract_tmul, map_smul]
    rfl
  · intro m n hm hn
    rw [map_add, map_add, hm, hn, map_add, map_add]

theorem pair_contract {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] {m : (L ≃ₐ[K] L) →* G} {M D : Rep.{u} IntegralScalar.{u} G}
    (q : Rep.res m M ≅ unitsRepresentation K L)
    (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (a : (M ⊗ D).V) :
    pairTensor q φ a = q.hom.hom (contract M (D := D) φ a) := by
  refine TensorProduct.inductionOn (R := IntegralScalar.{u}) (M := M.V) (N := D.V)
    (motive := fun z => pairTensor q φ z = q.hom.hom (contract M (D := D) φ z)) a ?_ ?_
  · intro x d
    rw [pairTensor, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, contract_tmul]
    exact (q.hom.hom.toLinearMap.map_smul (φ d) x).symm
  · intro x y hx hy
    rw [map_add, hx, hy, map_add, map_add]

variable {F E : Type u} [Field F] [Field E] [NumberField E] [Algebra F E]
  {M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}
  {ι : Type z} (W : Finset (FinitePlace E))

private theorem open_components [Finite ι]
    (φ : ι → D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) :
    IsOpen (regularComponents (D := D) W φ) := by
  have hc (i : ι) : Continuous (fun y : CharacterValues D W => (y (φ i)).toMul) :=
    continuous_apply (φ i)
  unfold regularComponents
  rw [Set.ofPred_and]
  apply IsOpen.inter
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun w =>
      isOpen_ne_fun ((continuous_apply w).comp (hc i).fst) continuous_const
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun w =>
      isOpen_ne_fun ((continuous_apply w).comp (hc i).snd) continuous_const

private theorem coordinates_principal (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (a : (unitsRepresentation F E ⊗ D).ρ.invariants) :
    (coordinates D W (principal D a) φ).toMul = localDiagonal W
      (@Additive.toMul Eˣ (contract (unitsRepresentation F E) (D := D) φ a.val)) := by
  exact congrArg (fun b : (relativeIdeleRepresentation F E).V =>
    @Additive.toMul (LocalUnits W) (components W b))
    (contract_map (principalIdeleCoefficients F E) (D := D) φ a.val)

omit [NumberField E] in
private theorem unit_ne (L : Type u) [Field L] [Algebra E L] (x : Eˣ) :
    Units.map (algebraMap E L).toMonoidHom x ≠ 1 ↔ x ≠ 1 := by
  have hi : Function.Injective (Units.map (algebraMap E L).toMonoidHom) :=
    Units.map_injective (algebraMap E L).injective
  rw [← map_one (Units.map (algebraMap E L).toMonoidHom), ne_eq, ne_eq, hi.eq_iff]

variable [NumberField F] [IsGalois F E] (P : FullPlace M) {T : Type v} [AddCommGroup T]
  (t : (M ⊗ D).ρ.invariants ≃+ T)

local instance : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2

private theorem read_principal (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (a : (unitsRepresentation F E ⊗ D).ρ.invariants) :
    tensorCharacter P.q t φ (P.readAt t (principal D a)) = Additive.ofMul
      (Units.map (algebraMap E (P.w.1.adicCompletion E)).toMonoidHom
        (@Additive.toMul Eˣ (contract (unitsRepresentation F E) (D := D) φ a.val))) := by
  let b := ((Rep.invariantsFunctor _ _).map (P.projection ⊗ₘ 𝟙 D)).hom (principal D a)
  change pairTensor P.q φ (t.symm (t b)).val = _
  rw [AddEquiv.symm_apply_apply]
  let j := principalIdeleCoefficients F E ⊗ₘ 𝟙 D
  change pairTensor P.q φ ((P.projection ⊗ₘ 𝟙 D).hom (j.hom a.val)) = _
  unfold j
  rw [pair_contract, contract_map, contract_map]
  exact congrArg (fun f : unitsRepresentation (padicField P.v).Carrier
    (P.w.1.adicCompletion E) ⟶ unitsRepresentation (padicField P.v).Carrier
    (P.w.1.adicCompletion E) => f.hom (Additive.ofMul
      (Units.map (algebraMap E (P.w.1.adicCompletion E)).toMonoidHom
        (@Additive.toMul Eˣ (contract (unitsRepresentation F E) (D := D) φ a.val))))) P.q.inv_hom_id

end TorusNorm

open TorusNorm

theorem torusCoordinateRegularity : TorusCoordinateRegularityStatement.{u,v,z} := by
  intro F E _ _ _ _ _ _ M D P T _ t W ι _ φ
  refine ⟨open_components W (D := D) φ, ?_⟩
  intro a
  constructor
  · apply forall_congr'
    intro i
    rw [read_principal]
    exact unit_ne (P.w.1.adicCompletion E) (@Additive.toMul Eˣ
      (contract (unitsRepresentation F E) (D := D) (φ i) a.val))
  · intro ha
    constructor
    · intro i w
      rw [coordinates_principal]
      exact (unit_ne (InfiniteCompletion E w) _).mpr (ha i)
    · intro i w
      rw [coordinates_principal]
      exact (unit_ne (FiniteCompletion E w.val) _).mpr (ha i)

end Langlands.Stabilization.Ordinary.Local
