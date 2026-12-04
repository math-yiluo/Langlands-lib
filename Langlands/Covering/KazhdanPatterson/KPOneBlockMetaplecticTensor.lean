import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Group.GL.OneBlockShape
import Langlands.Covering.KazhdanPatterson.RefinedBlockPowerTensor
import Langlands.Covering.KazhdanPatterson.BlockTensorTransfer
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Covering.KazhdanPatterson.RefinedBlockPowerPresentation
import Langlands.Group.GL.AdjacentMergeShape

/-! # A genuine representation as a metaplectic tensor product along one block -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

/-- The root shape with all simple roots is the one-block shape. -/
theorem kpRootShape_univ_eq_oneBlockShape (s : ℕ) (hs : 0 < s) :
    kpRootShape s Finset.univ = CuspidalSupport.LeviAdmissibility.oneBlock s hs := by
  have hc := (kpRootShape s Finset.univ).cuts_card
  rw [kpRootShape_cuts, Finset.compl_univ, Finset.card_empty] at hc
  have hp : (kpRootShape s Finset.univ).length ≠ 0 := by
    intro h
    have hsum := (kpRootShape s Finset.univ).sum_eq
    have : IsEmpty (Fin (kpRootShape s Finset.univ).length) := Fin.isEmpty_iff.mpr h
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    omega
  have hl : (kpRootShape s Finset.univ).length = 1 := by omega
  exact BlockShape.ext_of_size hl fun i => (kpRootShape s Finset.univ).singleBlock_size hl i

/-- The identification of covered Levis attached to matching root and block data preserves
the underlying elements of the cover. -/
theorem kpShapeLeviEquiv_symm_val {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (I : Finset (Fin (r - 1))) {B : BlockShape r}
    (hB : kpRootShape r I = B) (x : leviPreimage B σ) :
    letI : TopologicalSpace (σ).Extension := D.topology
    (((kpShapeLeviEquiv σ D I hB).symm x : kpStandardLevi σ I) : (σ).Extension) = x := by
  let : TopologicalSpace (σ).Extension := D.topology
  subst hB
  rfl

private theorem hom_injective_of_iso' {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0, u, u} ℂ G} (e : X ≅ Y) : Function.Injective (SmoothRep.hom e.hom) := by
  intro x y hxy
  have hx : SmoothRep.hom (e.hom ≫ e.inv) x = SmoothRep.hom e.inv (SmoothRep.hom e.hom x) := rfl
  have hy : SmoothRep.hom (e.hom ≫ e.inv) y = SmoothRep.hom e.inv (SmoothRep.hom e.hom y) := rfl
  rw [e.hom_inv_id] at hx hy
  exact hx.trans ((congrArg (SmoothRep.hom e.inv) hxy).trans hy.symm)

/-- The tensor product over a one-point index set intertwines the external action with the
action of the single factor. -/
private theorem subsingletonEquiv_comp_external {ι : Type*} [Subsingleton ι] (i₀ : ι)
    {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g : ι → G) :
    (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : ι => V) i₀).toLinearMap ∘ₗ
        FiniteTensor.external (fun _ : ι => ρ) g =
      ρ (g i₀) ∘ₗ (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : ι => V) i₀).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    FiniteTensor.external_tprod, LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_apply_tprod]

section OneBlock

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ} (hs : 0 < s)
  (κ₀ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : LocalSplitData (projection (κ₀.pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "σ" => κ₀.pointwiseMul (determinantTwist H c)
local notation "B₁" => CuspidalSupport.LeviAdmissibility.oneBlock s hs
local notation "e₁" => kpShapeLeviEquiv σ D Finset.univ (kpRootShape_univ_eq_oneBlockShape s hs)

/-- Jacquet restriction along the one-block shape is restriction of the action to its covered
Levi, which is the whole cover. -/
def oneBlockJacquetIso (π : letI := D.topology; GenuineSmoothRep.{u, u, u} (inl σ) ε) :
    letI : TopologicalSpace (σ).Extension := D.topology
    ((kpNormalizedJacquet σ D hn ε B₁).obj π).obj ≅
      SmoothRep.pullback (e₁).symm (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj) := by
  letI : TopologicalSpace (σ).Extension := D.topology
  let J := (kpNormalizedJacquet σ D hn ε B₁).obj π
  let h1 := kpNormalizedJacquetShapeIso σ D hn ε Finset.univ
    (kpRootShape_univ_eq_oneBlockShape s hs) π
  let h2 := kpLeviJacquet_identityIso σ D hn Finset.univ
    (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj)
  exact (SmoothRep.pullbackSymmIso (e₁) J.obj).symm ≪≫
    (SmoothRep.pullbackFunctor (e₁).symm).mapIso (h1 ≪≫ h2)

theorem oneBlockJacquetIso_hom_apply (π : letI := D.topology; GenuineSmoothRep.{u, u, u} (inl σ) ε)
    (x : leviPreimage B₁ σ) (v : ((kpNormalizedJacquet σ D hn ε B₁).obj π).obj) :
    letI : TopologicalSpace (σ).Extension := D.topology
    SmoothRep.hom (oneBlockJacquetIso hs κ₀ hn H c D ε π).hom
        (((kpNormalizedJacquet σ D hn ε B₁).obj π).obj.representation x v) =
      π.obj.representation (x : (σ).Extension)
        (SmoothRep.hom (oneBlockJacquetIso hs κ₀ hn H c D ε π).hom v) := by
  let : TopologicalSpace (σ).Extension := D.topology
  have h := Representation.IntertwiningMap.isIntertwining _ _
    (SmoothRep.hom (oneBlockJacquetIso hs κ₀ hn H c D ε π).hom) x v
  rw [h]
  change π.obj.representation (((e₁).symm x : kpStandardLevi σ Finset.univ) : (σ).Extension) _ = _
  rw [kpShapeLeviEquiv_symm_val]

theorem oneBlockJacquetIso_inv_apply (π : letI := D.topology; GenuineSmoothRep.{u, u, u} (inl σ) ε)
    (x : leviPreimage B₁ σ) (w : π.obj) :
    letI : TopologicalSpace (σ).Extension := D.topology
    SmoothRep.hom (oneBlockJacquetIso hs κ₀ hn H c D ε π).inv
        (π.obj.representation (x : (σ).Extension) w) =
      ((kpNormalizedJacquet σ D hn ε B₁).obj π).obj.representation x
        (SmoothRep.hom (oneBlockJacquetIso hs κ₀ hn H c D ε π).inv w) := by
  let : TopologicalSpace (σ).Extension := D.topology
  let Ψ := oneBlockJacquetIso hs κ₀ hn H c D ε π
  apply hom_injective_of_iso' Ψ
  rw [oneBlockJacquetIso_hom_apply]
  have hw (u : π.obj) : SmoothRep.hom Ψ.hom (SmoothRep.hom Ψ.inv u) = u := by
    change SmoothRep.hom (Ψ.inv ≫ Ψ.hom) u = u
    rw [Ψ.inv_hom_id]
    rfl
  rw [hw, hw]

variable (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle (CuspidalSupport.LeviAdmissibility.oneBlock s hs) (fun _ => κ₀) H c)
    (κ₀.pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
    ((CuspidalSupport.LeviAdmissibility.oneBlock s hs).leviEmbedding F))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hA in
/-- A determinant-power element of the one-block covered Levi, presented by a block element
with trivial comparison cochain, is that block element. -/
theorem oneBlock_powerPresentation_val (hm : ∀ g, m.cochain g = 1)
    (y : ∀ i, powerFactorPreimage B₁ n (fun _ => κ₀) H c i) :
    (((localAmbientPowerPresentation B₁ n (fun _ => κ₀) H c σ m hA Nat.one_pos).projection y :
      powerLeviPreimage B₁ n σ) : (σ).Extension) = (y ⟨0, Nat.one_pos⟩).val := by
  have h := localAmbientPowerPresentation_val B₁ n H c hA (fun _ => κ₀) σ m Nat.one_pos y
  refine h.trans (NormalizedTwoCocycle.Extension.ext ?_ ?_)
  · change (∏ i : Fin 1, (y i).val.left) * m.cochain _ = (y ⟨0, Nat.one_pos⟩).val.left
    rw [Fin.prod_univ_one, hm, mul_one]
    rfl
  · exact Langlands.Classification.QuotientHom.oneBlock_leviEmbedding s hs _

set_option maxHeartbeats 3000000 in
include hA in
/-- An irreducible genuine representation is a metaplectic tensor product of itself along the
one-block shape, for its own central character, once its Jacquet module along that shape is
read on the one-block covered Levi. -/
theorem isGenuineMetaplecticTensorProduct_oneBlockShape (hm : ∀ g, m.cochain g = 1)
    (π : letI := D.topology; GenuineSmoothRep.{u, u, u} (inl σ) ε)
    (hπ : letI := D.topology; π.obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hω : letI := D.topology;
      ∀ (z : Subgroup.center (σ).Extension) (v : π.obj),
        π.obj.representation (z : (σ).Extension) v = (ω z : ℂ) • v) :
    IsGenuineMetaplecticTensorProduct B₁ n σ hn D ε (fun _ => κ₀) H c m hA (fun _ => D)
      Nat.one_pos (fun _ => π) ω ((kpNormalizedJacquet σ D hn ε B₁).obj π) := by
  let : TopologicalSpace (σ).Extension := D.topology
  let J := (kpNormalizedJacquet σ D hn ε B₁).obj π
  let Ψ := oneBlockJacquetIso hs κ₀ hn H c D ε π
  have hirr : J.obj.IsIrreducible := by
    apply SmoothRep.isIrreducible_of_iso Ψ.symm
    rw [smoothPullback_isIrreducible_iff, smoothPullback_isIrreducible_iff]
    exact hπ
  refine ⟨hirr, ?_, ?_⟩
  · intro z v
    apply hom_injective_of_iso' Ψ
    rw [oneBlockJacquetIso_hom_apply, map_smul]
    exact hω z _
  · let : Nontrivial π.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (σ).Extension)
      (π.obj.representation.asModule)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : π.obj)
    let E := coveredLeviBlockPowerTensor B₁ n σ hn D ε (fun _ => κ₀) H c m hA (fun _ => D)
      Nat.one_pos (fun _ => π)
    let : Subsingleton (Fin (B₁).length) := (inferInstance : Subsingleton (Fin 1))
    let i₀ : Fin (B₁).length := ⟨0, Nat.one_pos⟩
    let φ : E.obj →ₗ[ℂ] π.obj :=
      (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin (B₁).length => (π.obj : Type u))
        i₀).toLinearMap
    let T : E.obj →ₗ[ℂ] J.obj := (SmoothRep.hom Ψ.inv).toLinearMap ∘ₗ φ
    have hT : ∀ g : coveredLeviPowerSubgroup B₁ n σ,
        T ∘ₗ E.obj.representation g =
          ((coveredLeviPowerRestriction B₁ n σ D ε).obj J).obj.representation g ∘ₗ T := by
      intro g
      change T ∘ₗ E.obj.representation g = J.obj.representation (g : leviPreimage B₁ σ) ∘ₗ T
      refine ((coveredLeviPowerEquiv B₁ n σ).surjective g).elim fun x hx => ?_
      subst hx
      refine ((localAmbientPowerPresentation B₁ n (fun _ => κ₀) H c σ m hA
        Nat.one_pos).surjective x).elim fun y hy => ?_
      subst hy
      have hE := coveredLeviBlockPowerTensor_apply B₁ n σ hn D ε (fun _ => κ₀) H c m hA
        (fun _ => D) Nat.one_pos (fun _ => π) y
      rw [hE]
      apply LinearMap.ext
      intro t
      change SmoothRep.hom Ψ.inv (φ (FiniteTensor.external (fun _ => π.obj.representation)
          (fun i => (y i).val) t)) = J.obj.representation _ (SmoothRep.hom Ψ.inv (φ t))
      have h1 := LinearMap.congr_fun
        (subsingletonEquiv_comp_external i₀ π.obj.representation (fun i => (y i).val)) t
      change φ (FiniteTensor.external (fun _ => π.obj.representation) (fun i => (y i).val) t) =
        π.obj.representation (y i₀).val (φ t) at h1
      rw [h1]
      refine Eq.trans ?_ (oneBlockJacquetIso_inv_apply hs κ₀ hn H c D ε π _ (φ t))
      congr 2
      exact congrArg (fun g => π.obj.representation g)
        (oneBlock_powerPresentation_val hs κ₀ H c hA m hm y).symm
    let f : IntertwiningMap E.obj.representation
        ((coveredLeviPowerRestriction B₁ n σ D ε).obj J).obj.representation :=
      ⟨T, hT⟩
    refine ⟨SmoothRep.ofHom f, (PiTensorProduct.subsingletonEquiv (R := ℂ)
      (s := fun _ : Fin (B₁).length => (π.obj : Type u)) i₀).symm v₀, ?_⟩
    change SmoothRep.hom Ψ.inv (φ _) ≠ 0
    intro h
    apply hv₀
    apply hom_injective_of_iso' Ψ.symm
    have h' : φ ((PiTensorProduct.subsingletonEquiv (R := ℂ)
        (s := fun _ : Fin (B₁).length => (π.obj : Type u)) i₀).symm v₀) = v₀ :=
      LinearEquiv.apply_symm_apply _ _
    change SmoothRep.hom Ψ.inv v₀ = SmoothRep.hom Ψ.inv 0
    rw [map_zero, ← h']
    exact h

end OneBlock

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

include hA in
/-- The one-block statement for any shape equal to the one-block shape and any family of block
representations heterogeneously equal to the constant family. -/
theorem isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape {s : ℕ} (hs : 0 < s)
    (S' : BlockShape s) (hS' : S' = CuspidalSupport.LeviAdmissibility.oneBlock s hs)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle S' (fun j => K (S'.size j)) H c)
      ((K s).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (S'.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1) (hpos : 0 < S'.length)
    (α : ∀ j : Fin S'.length, KPFamilyRep K H c ε D (S'.size j))
    (π : KPFamilyRep K H c ε D s) (hα : HEq α (fun _ : Fin 1 => π))
    (hπ : letI := (D s).topology; π.obj.IsIrreducible)
    (ω : Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hω : letI := (D s).topology;
      ∀ (z : Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension) (v : π.obj),
        π.obj.representation (z : ((K s).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v) :
    IsGenuineMetaplecticTensorProduct S' n ((K s).pointwiseMul (determinantTwist H c)) hn (D s) ε
      (fun j => K (S'.size j)) H c m hA (fun j => D (S'.size j)) hpos α ω
      ((kpNormalizedJacquet ((K s).pointwiseMul (determinantTwist H c)) (D s) hn ε S').obj π) := by
  subst hS'
  obtain rfl := eq_of_heq hα
  exact isGenuineMetaplecticTensorProduct_oneBlockShape hs (K s) hn H c (D s) ε hA m hm π hπ ω hω

end Family

end Langlands.KazhdanPatterson
