import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductCentralCharacter

/-! # Changing the ambient central character of a metaplectic tensor product -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open CategoryTheory

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)

/-- Twist a genuine Levi representation by a smooth character of the ambient cover that is
trivial on the ambient determinant-power preimage. -/
def coveredLeviDeterminantPowerTwist
    (χ : letI : TopologicalSpace σ.Extension := D.topology; Induction.SmoothCharacter ℂ σ.Extension)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ x ∈ determinantPowerPreimage σ e, χ.toMonoidHom x = 1) :
    letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε ⥤
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε :=
  letI : TopologicalSpace σ.Extension := D.topology
  GenuineSmoothRep.twistFunctor _ ε (χ.toMonoidHom.comp (leviPreimage B σ).subtype)
    (χ.isOpen_ker.preimage continuous_subtype_val) (fun a => by
      change χ.toMonoidHom (inl σ a) = 1
      apply hχ
      change projection σ (inl σ a) ∈ determinantPowerSubgroup e r F
      rw [NormalizedTwoCocycle.Extension.projection_inl]
      exact Subgroup.one_mem _)

variable (he : (e : F) ≠ 0)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε)
  (ω ω' : Subgroup.center σ.Extension →* ℂˣ)
  (τ : letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)
  (χ : letI : TopologicalSpace σ.Extension := D.topology; Induction.SmoothCharacter ℂ σ.Extension)
  (hχ : letI : TopologicalSpace σ.Extension := D.topology
    ∀ x ∈ determinantPowerPreimage σ e, χ.toMonoidHom x = 1)

local notation "IsProduct" => IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π

set_option maxHeartbeats 1000000 in
/-- A twist trivial on the ambient determinant-power subgroup changes the central character by
restriction to the ambient centre and leaves the witnessing intertwiner on the smaller subgroup. -/
theorem IsGenuineMetaplecticTensorProduct.determinantPowerTwist
    (hω : letI : TopologicalSpace σ.Extension := D.topology
      ∀ z : Subgroup.center σ.Extension, χ.toMonoidHom z * ω z = ω' z)
    (hτ : IsProduct ω τ) :
    IsProduct ω' ((coveredLeviDeterminantPowerTwist B e σ D ε χ hχ).obj τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let X := (coveredLeviDeterminantPowerTwist B e σ D ε χ hχ).obj τ
  obtain ⟨hirr, hcenter, f, v, hv⟩ := hτ
  change IsProduct ω' X
  refine ⟨?_, ?_, ?_⟩
  · exact (SmoothRep.isIrreducible_twist_iff (χ.toMonoidHom.comp (leviPreimage B σ).subtype)
      (χ.isOpen_ker.preimage continuous_subtype_val) τ.obj).mpr hirr
  · intro z w
    let w₀ : τ.obj := w
    change (χ.toMonoidHom z.val : ℂ) •
      τ.obj.representation ⟨z.val, center_le_leviPreimage B σ z.property⟩ w₀ = (ω' z : ℂ) • w₀
    rw [hcenter z w₀, smul_smul, ← Units.val_mul, hω z]
  · let T := (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj
    let R := coveredLeviPowerRestriction B e σ D ε
    let g : T.representation.IntertwiningMap (R.obj X).obj.representation :=
      { toLinearMap := (SmoothRep.hom f).toLinearMap
        isIntertwining' := fun x => by
          have hx := (mem_coveredLeviPowerSubgroup_iff B e σ x.val).mp x.property
          have h1 := hχ x.val.val (powerLeviPreimage_le_determinantPowerPreimage B e σ hx)
          ext w
          change SmoothRep.hom f (T.representation x w) =
            (χ.toMonoidHom x.val.val : ℂ) • τ.obj.representation x.val (SmoothRep.hom f w)
          rw [h1, Units.val_one, one_smul]
          exact (SmoothRep.hom f).isIntertwining _ _ x w }
    exact ⟨SmoothRep.ofHom g, v, hv⟩

end Langlands.KazhdanPatterson
