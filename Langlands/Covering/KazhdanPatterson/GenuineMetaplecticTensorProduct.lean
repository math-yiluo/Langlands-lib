import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # The metaplectic tensor product of genuine representations of the blocks

A predicate on genuine smooth representations of a covered standard Levi: irreducibility, a
prescribed character of the centre of the ambient cover, and a nonzero intertwiner from the
tensor product of the restrictions of given block representations to the determinant-power
subgroups. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

/-- Restriction of a genuine smooth representation of a twisted block cover to the preimage of
the block matrices whose determinant is an `e`-th power. -/
def blockPowerRestriction (i : Fin B.length) :
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε ⥤
      GenuineSmoothRep.{uA, max uF uA, uV} (powerFactorCoefficientInclusion B e κ H c i) ε :=
  letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
  GenuineSmoothRep.restrictSubgroupFunctor _ ε (powerFactorPreimage B e κ H c i)
    (fun a => (powerFactorCoefficientInclusion B e κ H c i a).property)

/-- Restriction of a genuine smooth representation of the covered Levi to its determinant-power
subgroup. -/
def coveredLeviPowerRestriction :
    letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε ⥤
      GenuineSmoothRep.{uA, max uF uA, uV} (coveredLeviPowerCoefficientInclusion B e σ) ε :=
  letI : TopologicalSpace σ.Extension := D.topology
  GenuineSmoothRep.restrictSubgroupFunctor _ ε (coveredLeviPowerSubgroup B e σ)
    (leviPreimageCoefficientInclusion_mem_coveredLeviPowerSubgroup B e σ)

/-- The tensor product of the restrictions of genuine block representations to the
determinant-power preimages, as a genuine smooth representation of the determinant-power
subgroup of the covered Levi. -/
def coveredLeviBlockPowerTensor
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (coveredLeviPowerCoefficientInclusion B e σ) ε :=
  coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB
    (fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i))

/-- `τ` is a metaplectic tensor product of the block representations `π i` with respect to the
character `ω` of the centre of the ambient cover: it is irreducible, the centre of the ambient
cover acts on it through `ω`, and some intertwiner from the tensor product of the restrictions of
the `π i` to the determinant-power preimages into the restriction of `τ` to the determinant-power
subgroup of the covered Levi is nonzero. -/
def IsGenuineMetaplecticTensorProduct
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε) : Prop :=
  letI : TopologicalSpace σ.Extension := D.topology
  τ.obj.IsIrreducible ∧
    (∀ (z : Subgroup.center σ.Extension) (v : τ.obj),
      τ.obj.representation
        (⟨(z : σ.Extension), center_le_leviPreimage B σ z.property⟩ : leviPreimage B σ) v =
          (ω z : ℂ) • v) ∧
    ∃ (f : (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj ⟶
        ((coveredLeviPowerRestriction B e σ D ε).obj τ).obj)
      (x : (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj),
      SmoothRep.hom f x ≠ 0

/-- The predicate depends only on the isomorphism class of `τ`. -/
theorem IsGenuineMetaplecticTensorProduct.of_iso
    {π : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε}
    {ω : Subgroup.center σ.Extension →* ℂˣ}
    {τ τ' : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε}
    (i : τ ≅ τ')
    (h : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ) :
    IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ' := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨hirr, hω, f, x, hx⟩ := h
  let j : τ.obj ≅ τ'.obj := (ObjectProperty.ι _).mapIso i
  have hji : ∀ v : τ'.obj, SmoothRep.hom j.hom (SmoothRep.hom j.inv v) = v := fun v => by
    change SmoothRep.hom (j.inv ≫ j.hom) v = v
    rw [j.inv_hom_id]
    rfl
  refine ⟨SmoothRep.isIrreducible_of_iso j hirr, ?_, ?_⟩
  · intro z v
    rw [← hji v, ← (SmoothRep.hom j.hom).isIntertwining, hω z, map_smul]
  · let k := (coveredLeviPowerRestriction B e σ D ε).map i.hom
    have hk : ∀ w, SmoothRep.hom k.hom w = SmoothRep.hom j.hom w := fun _ => rfl
    have hinj : ∀ w, SmoothRep.hom j.hom w = 0 → w = 0 := fun w hw => by
      have h2 : SmoothRep.hom (j.hom ≫ j.inv) w = SmoothRep.hom j.inv 0 := by
        rw [SmoothRep.hom_comp]
        exact congrArg (SmoothRep.hom j.inv) hw
      rw [j.hom_inv_id, map_zero] at h2
      exact h2
    refine ⟨f ≫ k.hom, x, fun h0 => hx (hinj _ ?_)⟩
    rw [← hk]
    exact h0

end Langlands.KazhdanPatterson
