import Langlands.Covering.KazhdanPatterson.AmbientPowerLeviTopology
import Langlands.Covering.KazhdanPatterson.CentralCharacterExtension
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.Representation.Parabolic.LeviCenterRestriction

/-! # The extension by a central character on the covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- The centre of the ambient cover lies in the full preimage of every standard Levi. -/
theorem center_le_leviPreimage : Subgroup.center σ.Extension ≤ leviPreimage B σ := by
  intro x hx
  have hp : projection σ x ∈ Subgroup.center (GeneralLinear r F) :=
    Subgroup.map_center_le_center (f := projection σ)
      (fun g => ⟨NormalizedTwoCocycle.Extension.sectionMap σ g, rfl⟩) ⟨x, hx, rfl⟩
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hp
  obtain ⟨a, ha⟩ := hp
  exact ⟨fun i => GeneralLinear.scalar (n := B.size i) a,
    (B.leviEmbedding_diagonalScalar F a).trans ha⟩

/-- The centre of the ambient cover, as a subgroup of the covered Levi. -/
def coveredLeviAmbientCenter : Subgroup (leviPreimage B σ) :=
  (Subgroup.center σ.Extension).subgroupOf (leviPreimage B σ)

instance : (coveredLeviAmbientCenter B σ).Normal :=
  inferInstanceAs (((Subgroup.center σ.Extension).subgroupOf (leviPreimage B σ)).Normal)

/-- The ambient centre is identified with its copy inside the covered Levi. -/
def coveredLeviAmbientCenterEquiv : coveredLeviAmbientCenter B σ ≃* Subgroup.center σ.Extension :=
  Subgroup.subgroupOfEquivOfLe (center_le_leviPreimage B σ)

@[simp]
theorem coe_coveredLeviAmbientCenterEquiv (z : coveredLeviAmbientCenter B σ) :
    (coveredLeviAmbientCenterEquiv B σ z : σ.Extension) = (z : leviPreimage B σ) := rfl

/-- The ambient centre commutes with every subgroup of the covered Levi. -/
theorem coveredLeviAmbientCenter_le_centralizer (S : Subgroup (leviPreimage B σ)) :
    coveredLeviAmbientCenter B σ ≤ Subgroup.centralizer (S : Set (leviPreimage B σ)) := by
  intro z hz h _
  exact Subtype.ext (Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp hz) h.val)

/-- The coefficient inclusion in the full preimage of a standard Levi. -/
def leviPreimageCoefficientInclusion : A →* leviPreimage B σ :=
  (inl σ).codRestrict (leviPreimage B σ) (fun a => by
    change projection σ (inl σ a) ∈ (B.leviEmbedding F).range
    rw [NormalizedTwoCocycle.Extension.projection_inl]
    exact Subgroup.one_mem _)

/-- For roots of unity this is the coefficient inclusion of the genuine Levi category. -/
theorem leviPreimageCoefficientInclusion_eq_leviCoefficientInclusion {n : ℕ}
    (τ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) :
    leviPreimageCoefficientInclusion B τ = leviCoefficientInclusion τ B := rfl

/-- The coefficients lie in the determinant-power subgroup of the covered Levi. -/
theorem leviPreimageCoefficientInclusion_mem_coveredLeviPowerSubgroup (a : A) :
    leviPreimageCoefficientInclusion B σ a ∈ coveredLeviPowerSubgroup B e σ :=
  (mem_coveredLeviPowerSubgroup_iff B e σ _).mpr (powerLeviCoefficientInclusion B e σ a).property

/-- The coefficient inclusion in the determinant-power subgroup of the covered Levi. -/
def coveredLeviPowerCoefficientInclusion : A →* coveredLeviPowerSubgroup B e σ :=
  (leviPreimageCoefficientInclusion B σ).codRestrict _
    (leviPreimageCoefficientInclusion_mem_coveredLeviPowerSubgroup B e σ)

/-- The two coefficient inclusions agree under the nesting of the power preimages. -/
theorem coveredLeviPowerEquiv_comp_coefficientInclusion :
    (coveredLeviPowerEquiv B e σ).toMonoidHom.comp (powerLeviCoefficientInclusion B e σ) =
      coveredLeviPowerCoefficientInclusion B e σ := rfl

/-- The product of the ambient centre with the determinant-power subgroup of the covered Levi. -/
abbrev coveredLeviCenterPowerSubgroup : Subgroup (leviPreimage B σ) :=
  coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B e σ

instance : (coveredLeviCenterPowerSubgroup B e σ).Normal := Subgroup.sup_normal _ _

/-- Every commutator of the covered Levi lies in its determinant-power subgroup. -/
theorem commutatorElement_mem_coveredLeviPowerSubgroup (x y : leviPreimage B σ) :
    ⁅x, y⁆ ∈ coveredLeviPowerSubgroup B e σ := by
  change coveredLeviBlockProjection B σ ⁅x, y⁆ ∈ (blockPowerQuotientMap (F := F) B e).ker
  rw [mem_blockPowerQuotientMap_ker_iff, map_commutatorElement]
  intro i
  rw [mem_determinantPowerSubgroup]
  refine ⟨1, ?_⟩
  change (1 : Fˣ) ^ e = determinant ⁅coveredLeviBlockProjection B σ x i,
    coveredLeviBlockProjection B σ y i⁆
  rw [one_pow, map_commutatorElement, commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)]

/-- The coefficients of the cover lie in the commuting product. -/
theorem leviPreimageCoefficientInclusion_mem_coveredLeviCenterPowerSubgroup (a : A) :
    leviPreimageCoefficientInclusion B σ a ∈ coveredLeviCenterPowerSubgroup B e σ :=
  le_sup_right (a := coveredLeviAmbientCenter B σ)
    (leviPreimageCoefficientInclusion_mem_coveredLeviPowerSubgroup B e σ a)

/-- Transport a character of the ambient centre to its copy inside the covered Levi. -/
def coveredLeviCenterCharacter (ω : Subgroup.center σ.Extension →* ℂˣ) :
    coveredLeviAmbientCenter B σ →* ℂˣ :=
  ω.comp (coveredLeviAmbientCenterEquiv B σ).toMonoidHom

section Topological

variable [TopologicalSpace σ.Extension]
  (hH : IsOpen (coveredLeviPowerSubgroup B e σ : Set (leviPreimage B σ)))
  (ε : FaithfulCoefficientCharacter A) (ω : Subgroup.center σ.Extension →* ℂˣ)
  (τ : GenuineSmoothRep.{uA, max uF uA, uV} (coveredLeviPowerCoefficientInclusion B e σ) ε)
  (hω : CentralCharacterCompatible (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
    (coveredLeviCenterCharacter B σ ω) τ.obj.representation)

include hω in
/-- On a nonzero representation, a compatible character of the centre is genuine. -/
theorem genuine_of_centralCharacterCompatible [Nontrivial τ.obj] (a : A) :
    ω ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : τ.obj)
  let z : coveredLeviAmbientCenter B σ := ⟨leviPreimageCoefficientInclusion B σ a,
    Subgroup.mem_subgroupOf.mpr (σ.inl_mem_center a)⟩
  have h1 := hω z (leviPreimageCoefficientInclusion_mem_coveredLeviPowerSubgroup B e σ a) v
  have h2 := τ.property a v
  have h : ((ω ⟨inl σ a, σ.inl_mem_center a⟩ : ℂˣ) : ℂ) • v = (ε.val a : ℂ) • v := h1.symm.trans h2
  exact Units.ext (smul_left_injective ℂ hv h)

/-- The extension of a genuine smooth representation of the open determinant-power subgroup of the
covered Levi to its product with the ambient centre, by a compatible character of the centre. -/
def coveredLeviCentralExtension :
    GenuineSmoothRep.{uA, max uF uA, uV} ((leviPreimageCoefficientInclusion B σ).codRestrict
      (coveredLeviCenterPowerSubgroup B e σ)
      (leviPreimageCoefficientInclusion_mem_coveredLeviCenterPowerSubgroup B e σ)) ε :=
  genuineCentralCharacterExtension (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
    (coveredLeviAmbientCenter_le_centralizer B σ _) (leviPreimageCoefficientInclusion B σ)
    (leviPreimageCoefficientInclusion_mem_coveredLeviPowerSubgroup B e σ) ε hH
    (coveredLeviCenterCharacter B σ ω) τ hω

/-- A product of a central element and a determinant-power element acts by the character
times the given action. -/
theorem coveredLeviCentralExtension_product (z : coveredLeviAmbientCenter B σ)
    (h : coveredLeviPowerSubgroup B e σ) (v : τ.obj) :
    (coveredLeviCentralExtension B e σ hH ε ω τ hω).obj.representation
      (commutingProductHom _ _ (coveredLeviAmbientCenter_le_centralizer B σ _) (z, h)) v =
      (ω (coveredLeviAmbientCenterEquiv B σ z) : ℂ) • τ.obj.representation h v :=
  centralCharacterExtension_product _ _ _ _ _ hω z h v

/-- The extension restricts to the given representation of the determinant-power subgroup. -/
@[simp]
theorem coveredLeviCentralExtension_power (h : coveredLeviPowerSubgroup B e σ) :
    (coveredLeviCentralExtension B e σ hH ε ω τ hω).obj.representation
      (Subgroup.inclusion le_sup_right h) = τ.obj.representation h :=
  centralCharacterExtension_inclusion_right _ _ _ _ _ hω h

/-- The ambient centre acts through the given character. -/
@[simp]
theorem coveredLeviCentralExtension_center (z : coveredLeviAmbientCenter B σ) (v : τ.obj) :
    (coveredLeviCentralExtension B e σ hH ε ω τ hω).obj.representation
      (Subgroup.inclusion le_sup_left z) v = (ω (coveredLeviAmbientCenterEquiv B σ z) : ℂ) • v :=
  centralCharacterExtension_inclusion_left _ _ _ _ _ hω z v

/-- An action on the same space with these two restrictions is the extension. -/
theorem eq_coveredLeviCentralExtension
    (π : Representation ℂ (coveredLeviCenterPowerSubgroup B e σ) τ.obj)
    (hπH : ∀ h : coveredLeviPowerSubgroup B e σ,
      π (Subgroup.inclusion le_sup_right h) = τ.obj.representation h)
    (hπZ : ∀ (z : coveredLeviAmbientCenter B σ) (v : τ.obj),
      π (Subgroup.inclusion le_sup_left z) v = (ω (coveredLeviAmbientCenterEquiv B σ z) : ℂ) • v) :
    π = (coveredLeviCentralExtension B e σ hH ε ω τ hω).obj.representation :=
  eq_centralCharacterExtension _ _ (coveredLeviAmbientCenter_le_centralizer B σ _) _ _ hω π hπH hπZ

/-- The extension is irreducible exactly when the given representation is. -/
theorem isIrreducible_coveredLeviCentralExtension_iff :
    (coveredLeviCentralExtension B e σ hH ε ω τ hω).obj.representation.IsIrreducible ↔
      τ.obj.representation.IsIrreducible :=
  isIrreducible_centralCharacterExtension_iff _ _ _ _ _ hω

end Topological

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ))

include he in
/-- The commuting product has finite index in the covered Levi. -/
theorem coveredLeviCenterPowerSubgroup_finiteIndex :
    (coveredLeviCenterPowerSubgroup B e σ).FiniteIndex := by
  let : (coveredLeviPowerSubgroup B e σ).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B e σ he
  exact Subgroup.finiteIndex_of_le le_sup_right

include he in
/-- The commuting product is open in the local covered Levi. -/
theorem isOpen_coveredLeviCenterPowerSubgroup :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpen (coveredLeviCenterPowerSubgroup B e σ : Set (leviPreimage B σ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact Subgroup.isOpen_mono le_sup_right (coveredLeviPowerOpenSubgroup B e σ he D).isOpen

variable (ε : FaithfulCoefficientCharacter A)

/-- Genuine smooth representations of the ambient determinant-power preimage, regarded on the
determinant-power subgroup of the covered Levi. -/
def coveredLeviPowerTransport :
    letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (powerLeviCoefficientInclusion B e σ) ε ⥤
      GenuineSmoothRep.{uA, max uF uA, uV} (coveredLeviPowerCoefficientInclusion B e σ) ε := by
  letI : TopologicalSpace σ.Extension := D.topology
  exact GenuineSmoothRep.pullbackFunctor _ ε (coveredLeviPowerEquivContinuous B e σ D).symm _ rfl

variable (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

/-- The smooth genuine tensor of determinant-power block actions, on the determinant-power
subgroup of the covered Levi. -/
def coveredLeviPowerTensor :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
      fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
    (∀ i, GenuineSmoothRep.{uA, max uF uA, uV} (powerFactorCoefficientInclusion B e κ H c i) ε) →
    GenuineSmoothRep.{uA, max uF uA, uV} (coveredLeviPowerCoefficientInclusion B e σ) ε := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  exact fun V => (coveredLeviPowerTransport B e σ D ε).obj
    (localAmbientPowerTensor B e κ H c σ m hexp he D Dᵢ hB ε V)

/-- The image of a tuple of block elements acts by the external tensor of the block actions. -/
theorem coveredLeviPowerTensor_projection :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
      fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
    ∀ (V : ∀ i, GenuineSmoothRep.{uA, max uF uA, uV} (powerFactorCoefficientInclusion B e κ H c i) ε)
      (x : ∀ i, powerFactorPreimage B e κ H c i),
      (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
        (coveredLeviPowerEquiv B e σ ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection x)) =
        FiniteTensor.external (fun i => (V i).obj.representation) x := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  intro V x
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  have h1 : (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
      (coveredLeviPowerEquiv B e σ (p.projection x)) =
      centralProductTensorAction (powerFactorCoefficientInclusion B e κ H c)
        (powerLeviCoefficientInclusion B e σ) p (fun i => (V i).obj.representation) ε
        (fun i => (V i).property) (p.projection x) := rfl
  rw [h1]
  exact centralProductTensorAction_projection (powerFactorCoefficientInclusion B e κ H c)
    (powerLeviCoefficientInclusion B e σ) p (fun i => (V i).obj.representation) ε
    (fun i => (V i).property) x

/-- Compatibility of the tensor with a character of the ambient centre, in terms of the block
actions. -/
theorem coveredLeviPowerTensor_compatible_iff (ω : Subgroup.center σ.Extension →* ℂˣ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
      fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
    ∀ V : ∀ i, GenuineSmoothRep.{uA, max uF uA, uV} (powerFactorCoefficientInclusion B e κ H c i) ε,
      CentralCharacterCompatible (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
          (coveredLeviCenterCharacter B σ ω)
          (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation ↔
        ∀ (x : ∀ i, powerFactorPreimage B e κ H c i)
          (hx : ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection x : σ.Extension) ∈
            Subgroup.center σ.Extension) v,
          FiniteTensor.external (fun i => (V i).obj.representation) x v = (ω ⟨_, hx⟩ : ℂ) • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  intro V
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  constructor
  · intro hω x hx v
    let z : leviPreimage B σ := ⟨(p.projection x : σ.Extension),
      powerLeviPreimage_le_leviPreimage B e σ (p.projection x).property⟩
    have hzZ : z ∈ coveredLeviAmbientCenter B σ := Subgroup.mem_subgroupOf.mpr hx
    have hzH : z ∈ coveredLeviPowerSubgroup B e σ :=
      (mem_coveredLeviPowerSubgroup_iff B e σ z).mpr (p.projection x).property
    have h := hω ⟨z, hzZ⟩ hzH v
    rw [show (⟨z, hzH⟩ : coveredLeviPowerSubgroup B e σ) =
      coveredLeviPowerEquiv B e σ (p.projection x) from rfl,
      coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V x] at h
    exact h
  · intro hV z hz v
    obtain ⟨x, hx⟩ := p.surjective ((coveredLeviPowerEquiv B e σ).symm ⟨z, hz⟩)
    have hc : (p.projection x : σ.Extension) ∈ Subgroup.center σ.Extension := by
      rw [hx]
      exact Subgroup.mem_subgroupOf.mp z.property
    have hzx : (⟨z, hz⟩ : coveredLeviPowerSubgroup B e σ) =
        coveredLeviPowerEquiv B e σ (p.projection x) := by
      rw [hx, MulEquiv.apply_symm_apply]
    have hωz : ω ⟨_, hc⟩ = coveredLeviCenterCharacter B σ ω z :=
      congrArg ω (Subtype.ext (show (p.projection x : σ.Extension) = ((z : leviPreimage B σ) : σ.Extension) by
        rw [hx]; rfl))
    have key := LinearMap.congr_fun
      (coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V x) v
    exact (congrArg (fun w => (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
      w v) hzx).trans (key.trans ((hV x hc v).trans (congrArg (fun t : ℂˣ => (t : ℂ) • v) hωz)))

end Local
end Langlands.KazhdanPatterson
