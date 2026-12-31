import Langlands.Endoscopy.Rigid.Global.TateLatticeRestriction
import Langlands.Endoscopy.Rigid.Global.TateLatticeGluing
import Langlands.Stabilization.Ordinary.Local.LocalTateTransportProof

/-! # Local expressions at the finite places -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

open _root_.CategoryTheory Tate groupCohomology ClassFieldTheory.Local
open Langlands.Global.CompletionPadic Stabilization.Ordinary.Local
open NumberField IsDedekindDomain Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality FundamentalClass
open scoped Classical NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "Q" => i.level.Quot
local notation "A" => Additive J

attribute [local instance] Index.quotientIdeleAction additiveAction

variable {X : Type u} [AddCommGroup X] (z : i.level.Quot → i.level.Quot → X →+ Additive (IdeleGroup (𝓞 i.field) i.field))

variable [DistribMulAction i.level.Quot X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hz : Cocycle z) (v : HeightOneSpectrum (𝓞 F))

private theorem on_identity {G : Type u} [Group G] (V : Rep.{u} IntegralScalar.{u} G)
    (a : groupCohomology V 2) (P : groupCohomology V 2 → Prop) (ha : P a) :
    P (groupCohomology.map (MonoidHom.id G) (Iso.refl V).hom 2 a) := by
  rw [Iso.refl_hom, groupCohomology.map_id]
  exact ha

private theorem tate_of_fundamental {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
    (L : Type u) [Field L] [Algebra K.Carrier L] [FiniteDimensional K.Carrier L]
    [IsGalois K.Carrier L] [Fintype Gal(L/K.Carrier)]
    (a : groupCohomology (unitsRepresentation K.Carrier L) 2)
    (ha : IsFundamentalClass K.Carrier L ((brauerInvariantFamily p).relative K L) a) :
    IsTateClass (unitsRepresentation K.Carrier L) a := by
  let M := unitsRepresentation K.Carrier L
  apply (localTateTransport p (brauerInvariantFamily p)
    (brauerInvariantFamily_spec.{u} p).1 K L _ (MonoidHom.id Gal(L/K.Carrier))
    Function.bijective_id M (Iso.refl M)).2 a
  exact on_identity M a (IsFundamentalClass K.Carrier L ((brauerInvariantFamily p).relative K L)) ha

local notation "w" => Subtype.val (i.finiteAbove ι v)
local notation "L" => HeightOneSpectrum.adicCompletion E w
local notation "K" => PadicField.Carrier (padicField v)
local notation "H" => Gal(L/K)
local notation "M" => unitsRepresentation K L
local notation "U" => localUnitsRepresentation v w
local notation "D" => Level.Quot (i.atPlace ι (Sum.inr v))
local notation "δ" => i.incl ι (Sum.inr v)
local notation "e" => i.finiteDecomposition ι v
private abbrev finCocycle : cocycles₂ M := (i.finiteFundamental ι v).toCocycle₂
private abbrev finRead : A →+ M := (ideleLocalProjection v w).hom.toLinearMap.toAddMonoidHom
private abbrev finInsert : M →+ A := (ideleLocalEmbedding v w).hom.toLinearMap.toAddMonoidHom

local notation "c" => finCocycle ι i v
local notation "p" => finRead ι i v
local notation "j" => finInsert ι i v

local instance : FiniteDimensional K L := FiniteExtension.local_finite v w
local instance : IsGalois K L := isGalois_adicCompletion v w
local instance : Fintype H := Fintype.ofFinite _

set_option synthInstance.maxHeartbeats 150000

private theorem finite_tate : IsTateClass M (H2π M c) :=
  tate_of_fundamental (padicField v) L _ (i.finiteFundamental_spec ι v)

private theorem fin_read (d : D) (a : A) : p (δ d • a) = (M).ρ (e d) (p a) := by
  change p ((relativeIdeleRepresentation F E).ρ (i.toGal ι (.inr v) d) a) = _
  rw [← i.finiteDecomposition_spec ι v d]
  exact Rep.hom_comm_apply (ideleLocalProjection v w) (e d) a

private theorem fin_insert (d : D) (a : M) : j ((M).ρ (e d) a) = δ d • j a := by
  change _ = (relativeIdeleRepresentation F E).ρ (i.toGal ι (.inr v) d) (j a)
  rw [← i.finiteDecomposition_spec ι v d]
  exact Rep.hom_comm_apply (ideleLocalEmbedding v w) (e d) a

include hz in
theorem finite_expression : Expression δ (proj ι i (.inr v)) z
    (fun d f => Additive.ofMul (i.tateLocal ι (.inr v) (d,f))) := by
  refine resolve _ _ _ hz _ e M c (finite_tate ι i v) p j (fin_read ι i v)
    (fin_insert ι i v) (fun _ _ _ => rfl) ⟨fun _ => 0, ?_⟩
  intro d f
  rw [smul_zero, sub_zero, add_zero, add_zero]
  rfl

include hz in
theorem good_expression (hg : Good ι i z v) :
    Expression δ (proj ι i (.inr v)) z (fun _ _ => 0) := by
  obtain ⟨π,hπ1,hπ⟩ := exists_fixed_uniformizer v w hg.1
  let R := unitsRetraction hπ1 hπ
  let I := localUnitsInclusion v w
  let J₀ := (j).comp I.hom.toLinearMap.toAddMonoidHom
  let J₁ := J₀.comp R.hom.toLinearMap.toAddMonoidHom
  have hJ (d : D) (a : U) : J₀ ((U).ρ (e d) a) = δ d • J₀ a := by
    change j (I.hom ((U).ρ (e d) a)) = _
    rw [Rep.hom_comm_apply, fin_insert]
    rfl
  refine resolve _ _ _ hz _ e M c (finite_tate ι i v) p J₁ (fin_read ι i v) ?_ ?_ ?_
  · intro d a
    change J₀ (R.hom ((M).ρ (e d) a)) = _
    rw [Rep.hom_comm_apply, hJ]
    rfl
  · intro d f x
    let a := z (δ d) (δ f) x
    obtain ⟨u,hu⟩ := hg.2 (δ d) (δ f) x
    have ha : I.hom (u.1 1) = p a := by
      have h := congrArg (fun t => t.1 1) hu
      change I.hom (u.1 1) = p ((relativeIdeleRepresentation F E).ρ 1 a) at h
      simpa only [map_one, Module.End.one_apply] using h
    have hRI (x : U) : R.hom (I.hom x) = x :=
      congrArg (fun f => Rep.Hom.hom f x) (localUnitsInclusion_comp_unitsRetraction v w hπ1 hπ)
    change j (I.hom (R.hom (p a))) = j (p a)
    rw [← ha,hRI]
  obtain ⟨b,hb⟩ := retract_boundary R (isZero_H2_localUnits_of_ramificationIdx v w hg.1) c
  refine ⟨fun g => J₀ (b g),fun d f => ?_⟩
  change J₀ (R.hom (c (e d,e f))) = _
  rw [hb (e d) (e f), map_add, map_sub, hJ, zero_add, map_mul]

end Langlands.Endoscopy.Rigid.Global.TateLattice
