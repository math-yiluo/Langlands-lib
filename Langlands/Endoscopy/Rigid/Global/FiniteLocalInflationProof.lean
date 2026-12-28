import Langlands.Endoscopy.Rigid.Global.TateFiniteInflationStatement
import Langlands.ClassFieldTheory.Global.CompletionTower

/-! # Inflation at the chosen finite places -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open NumberField IsDedekindDomain Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open ClassFieldTheory.Local FundamentalClass
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

namespace FiniteInflation

section Local

variable {p : ℕ} [Fact p.Prime] (k : PadicField.{u} p) (L M : Type u)
    [Field L] [Field M] [Algebra k.Carrier L] [Algebra k.Carrier M] [Algebra L M]
    [IsScalarTower k.Carrier L M] [FiniteDimensional k.Carrier L]
    [FiniteDimensional k.Carrier M] [FiniteDimensional L M]
    [IsGalois k.Carrier L] [IsGalois k.Carrier M]

/-- Inflation along a tower of finite Galois extensions of a local field,
expressed on multiplicative representatives of the fundamental classes. -/
theorem local_cochain (x : NormalizedTwoCocycle Gal(L/k.Carrier) Lˣ)
    (y : NormalizedTwoCocycle Gal(M/k.Carrier) Mˣ)
    (hx : IsFundamentalClass k.Carrier L ((brauerInvariantFamily p).relative k L)
      x.cohomologyClass)
    (hy : IsFundamentalClass k.Carrier M ((brauerInvariantFamily p).relative k M)
      y.cohomologyClass) :
    ∃ b : Gal(M/k.Carrier) → Mˣ, ∀ σ τ : Gal(M/k.Carrier),
      Units.map (algebraMap L M).toMonoidHom (x (σ.restrictNormal L, τ.restrictNormal L)) *
        b (σ * τ) = b σ * (σ • b τ) * y (σ, τ) ^ Module.finrank L M := by
  have h := InvariantFamily.fundamentalInflation_of_relativeClassFormation _
    (brauerInvariantFamily_spec p).1 k L M _ _ hx hy
  have hm : Module.finrank L M • y.cohomologyClass =
      groupCohomology.H2π (unitsRepresentation k.Carrier M)
        (Module.finrank L M • y.toCocycle₂) := (map_nsmul _ _ _).symm
  obtain ⟨b, hb⟩ := (map_H2π_eq_H2π_iff (AlgEquiv.restrictNormalHom L)
    (inflationCoefficients k.Carrier L M) x.toCocycle₂ (Module.finrank L M • y.toCocycle₂)).mp (h.trans hm)
  exact ⟨fun σ => @Additive.toMul Mˣ (b σ), fun σ τ => congrArg (@Additive.toMul Mˣ) (hb σ τ)⟩

end Local

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) {i j : Index F}
    (v : HeightOneSpectrum (𝓞 F))

local notation "E" => i.field
local notation "L" => j.field
local notation "w" => Subtype.val (i.finiteAbove ι v)
local notation "z" => Subtype.val (j.finiteAbove ι v)
local notation "Fv" => v.adicCompletion F
local notation "Ew" => HeightOneSpectrum.adicCompletion E w
local notation "Lz" => HeightOneSpectrum.adicCompletion L z
local notation "Di" => Level.Quot (i.atPlace ι (Sum.inr v))
local notation "Dj" => Level.Quot (j.atPlace ι (Sum.inr v))

variable [Algebra i.field j.field] [IsScalarTower F i.field j.field]

/-- The two lifts of the finite place are compatible because the two field
embeddings into the local algebraic closure agree on the smaller field. -/
theorem liesOver (hEL : ∀ x : E, (algebraMap E L x : AlgebraicClosure F) = x) :
    (z).asIdeal.LiesOver (w).asIdeal := by
  let w' := (z).under (𝓞 E)
  let hw' : w'.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot (z).asIdeal _ _
  let v' : FinitePlacesAbove E v := ⟨w', hw'⟩
  let c := (j.finiteEmbedding ι v).comp
    (IsScalarTower.toAlgHom Fv (w'.adicCompletion E) Lz)
  have hv' : v' = i.finiteAbove ι v := by
    refine eq_placeOfAlgHom ((ι.finite v).comp i.field.val) c ?_
    intro x
    change j.finiteEmbedding ι v (FiniteExtension.completionMap w' z
      (algebraMap E (w'.adicCompletion E) x)) = ι.finite v x
    rw [FiniteExtension.completionMap_coe, finiteEmbedding_apply, hEL]
  rw [← hv']
  exact ⟨rfl⟩

variable [(j.finiteAbove ι v).val.asIdeal.LiesOver (i.finiteAbove ι v).val.asIdeal]

/-- Restriction on the actual completed fields is the quotient map in the
coordinates of the chosen decomposition groups. -/
theorem restrict (h : i ≤ j)
    (hEL : ∀ x : E, (algebraMap E L x : AlgebraicClosure F) = x) (d : Dj) :
    (j.finiteDecomposition ι v d).restrictNormal Ew =
      i.finiteDecomposition ι v (quotMap (atPlace_le ι h (.inr v)) d) := by
  apply decompositionHom_injective v w
  rw [← CompletionTower.decompositionHom_restrictNormal, finiteDecomposition_spec,
    finiteDecomposition_spec]
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective d
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E L).injective
  rw [AlgEquiv.restrictNormal_commutes]
  apply j.field.val.injective
  change (j.toGal ι (.inr v) (QuotientGroup.mk σ) (algebraMap E L x) : AlgebraicClosure F) =
    (algebraMap E L (i.toGal ι (.inr v) (QuotientGroup.mk σ) x) : AlgebraicClosure F)
  rw [hEL, toGal_mk, toGal_mk, hEL]

/-- The degree multiplier in the inflation formula is the order of the local kernel. -/
theorem kernel_degree (h : i ≤ j) :
    Nat.card (quotMap (atPlace_le ι h (.inr v))).ker = Module.finrank Ew Lz := by
  let := isGalois_adicCompletion v w
  let := isGalois_adicCompletion v z
  have hcardi : Nat.card Di = Module.finrank Fv Ew :=
    (Nat.card_congr (i.finiteDecomposition ι v).toEquiv).trans (IsGalois.card_aut_eq_finrank _ _)
  have hcardj : Nat.card Dj = Module.finrank Fv Lz :=
    (Nat.card_congr (j.finiteDecomposition ι v).toEquiv).trans (IsGalois.card_aut_eq_finrank _ _)
  have hs : Function.Surjective (quotMap (atPlace_le ι h (.inr v))) := by
    intro a
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨QuotientGroup.mk σ, rfl⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Di))
  rw [Subgroup.card_ker_mul_card_of_surjective hs, hcardj, hcardi, mul_comm,
    Module.finrank_mul_finrank]

private theorem fibre_degree (h : i ≤ j) :
    (fibre (atPlace_le ι h (.inr v)) 1).card = Module.finrank Ew Lz := by
  rw [← kernel_degree ι v h, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun d => mem_fibre _ _ d

attribute [local instance] localIdeleAction

local notation "J" => IdeleGroup (𝓞 L) L
local notation "entry" => IdeleGroup.ofAdicCompletion (𝓞 L) L z
local notation "ρ" => j.finiteDecomposition ι v

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The finite comparison at the upper place, with values put into its single
idèle coordinate. -/
theorem idele_cochain (h : i ≤ j)
    (hEL : ∀ x : E, (algebraMap E L x : AlgebraicClosure F) = x) :
    let p := quotMap (atPlace_le ι h (.inr v))
    ∃ b : Dj → J, ∀ d e : Dj,
      entry (ideleCoordinate z (ideleInclusion (i.tateFinite ι v (p d, p e)))) * b (d * e) =
        b d * (d • b e) * (j.tateFinite ι v (d, e)) ^ (fibre (atPlace_le ι h (.inr v)) 1).card := by
  let : IsGalois (padicField v).Carrier Ew := isGalois_adicCompletion v w
  let : IsGalois (padicField v).Carrier Lz := isGalois_adicCompletion v z
  let : FiniteDimensional (padicField v).Carrier Ew := FiniteExtension.local_finite v w
  let : FiniteDimensional (padicField v).Carrier Lz := FiniteExtension.local_finite v z
  let : IsScalarTower (padicField v).Carrier Ew Lz := CompletionTower.isScalarTower_completion v w z
  obtain ⟨b, hb⟩ := local_cochain (padicField v) Ew Lz (i.finiteFundamental ι v)
    (j.finiteFundamental ι v) (i.finiteFundamental_spec ι v) (j.finiteFundamental_spec ι v)
  let p := quotMap (atPlace_le ι h (.inr v))
  refine ⟨fun d => entry (b (ρ d)), fun d e => ?_⟩
  have ha := congrArg entry (hb (ρ d) (ρ e))
  rw [restrict ι v h hEL, restrict ι v h hEL, map_mul, map_mul, map_mul, map_pow,
    ← finite_entry_smul] at ha
  change entry (ideleCoordinate z (ideleInclusion (IdeleGroup.ofAdicCompletion (𝓞 E) E w
    (i.finiteFundamental ι v (i.finiteDecomposition ι v (p d), i.finiteDecomposition ι v (p e)))))) *
      entry (b (ρ (d * e))) = entry (b (ρ d)) * (d • entry (b (ρ e))) *
        entry (j.finiteFundamental ι v (ρ d, ρ e)) ^ (fibre (atPlace_le ι h (.inr v)) 1).card
  rw [ideleCoordinate_ideleInclusion w z, ideleCoordinate_ofAdicCompletion_self,
    map_mul (j.finiteDecomposition ι v), fibre_degree ι v h]
  exact ha

end FiniteInflation

end Langlands.Endoscopy.Rigid.Global.Index

namespace Langlands.Endoscopy.Rigid.Global

universe u

/-- Local inflation for the chosen finite lifts in a tower of indices. -/
theorem tateFiniteInflation : TateFiniteInflationStatement.{u} := by
  intro F _ _ ι i j h _ _ _ v
  have hEL : ∀ x : i.field, (algebraMap i.field j.field x : AlgebraicClosure F) = x :=
    fun x => (IsScalarTower.algebraMap_apply i.field j.field (AlgebraicClosure F) x).symm
  have hw := Index.FiniteInflation.liesOver ι v (i := i) (j := j) hEL
  exact ⟨hw, Index.FiniteInflation.idele_cochain ι v h hEL⟩

end Langlands.Endoscopy.Rigid.Global
