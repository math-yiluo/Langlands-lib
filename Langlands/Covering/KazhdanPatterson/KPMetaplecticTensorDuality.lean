import Langlands.Covering.KazhdanPatterson.GenuineContragredient
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorAdmissibility
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Category.SubrepresentationRange
import Langlands.Representation.Category.Twist
import Langlands.Representation.CompactCoefficient.IsotypicSemisimplicityProof
import Langlands.Representation.Classification.Cosocle
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Smooth.Contragredient.Equivalence
import Langlands.Representation.Smooth.Contragredient.OpenRestriction
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Tensor.ProductFiltration
import Langlands.Representation.Tensor.SmoothDualInjectivityProof
import Langlands.Representation.Tensor.SmoothDualSurjectivityProof
import Langlands.Representation.Unitary.SquareIntegrableProof
import Langlands.Topology.Nonarchimedean.Subgroup

/-! # Smooth duality for metaplectic tensor products -/

noncomputable section

open CategoryTheory
open scoped MonoidAlgebra BigOperators

namespace Langlands.KazhdanPatterson

private def contragredientPullbackEquiv
    {G P V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (q : P →* G) (hc : Continuous q) (ho : IsOpenMap q) :
    Representation.Equiv ((smoothContragredient ρ).comp q) (smoothContragredient (ρ.comp q)) := by
  have hdual : Representation.dual (ρ.comp q) = ρ.dual.comp q := by
    apply MonoidHom.ext
    intro x
    apply LinearMap.ext
    intro ℓ
    apply LinearMap.ext
    intro v
    change ℓ (ρ (q x⁻¹) v) = ℓ (ρ (q x)⁻¹ v)
    rw [map_inv]
  have hs (ℓ : Module.Dual ℂ V) :
      IsSmoothVector (Representation.dual (ρ.comp q)) ℓ ↔ IsSmoothVector ρ.dual ℓ := by
    rw [hdual]
    constructor
    · rintro ⟨K, hK⟩
      refine ⟨⟨K.toSubgroup.map q, ho _ K.isOpen⟩, ?_⟩
      rintro ⟨_, y, hy, rfl⟩
      exact hK ⟨y, hy⟩
    · exact isSmoothVector_comp q hc
  refine Representation.Equiv.mk ?_ ?_
  · exact
      { toFun := fun ℓ => ⟨ℓ.val, (hs ℓ.val).mpr ℓ.property⟩
        invFun := fun ℓ => ⟨ℓ.val, (hs ℓ.val).mp ℓ.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  · intro g
    apply LinearMap.ext
    intro ℓ
    apply Subtype.ext
    exact (congrArg (fun a : Representation ℂ P (Module.Dual ℂ V) => a g ℓ.val) hdual).symm

private theorem exists_reverse_intertwiner
    {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation)
    (f : ρ.IntertwiningMap σ) (x : V) (hf : f x ≠ 0) :
    ∃ (g : σ.IntertwiningMap ρ) (y : W), g y ≠ 0 := by
  let _ := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  let _ := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp hσ
  let F := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f
  obtain ⟨C, hC⟩ := exists_isCompl F.ker
  obtain ⟨R, hR⟩ := exists_isCompl F.range
  let E := F.quotKerEquivRange.symm.trans (F.ker.quotientEquivOfIsCompl C hC)
  let ψ := C.subtype.comp (E.toLinearMap.comp (F.range.projectionOnto R hR))
  let g := (Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm ψ
  let y : F.range := ⟨F x, ⟨x, rfl⟩⟩
  refine ⟨g, f x, ?_⟩
  change ψ y.val ≠ 0
  change C.subtype (E (F.range.projectionOnto R hR y.val)) ≠ 0
  rw [Submodule.projectionOnto_apply_left]
  intro he
  have hy : y = 0 := E.injective (by simpa only [map_zero] using Subtype.ext he)
  exact hf (congrArg Subtype.val hy)

private theorem isSemisimple_external_of_irreducible_span
    {I : Type*} [Fintype I] {G V : I → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (d : I → ℕ) (W : ∀ i, Fin (d i) → Subrepresentation (ρ i))
    (hirr : ∀ i j, (W i j).toRepresentation.IsIrreducible)
    (hspan : ∀ i, (⨆ j, (W i j).toSubmodule) = ⊤) :
    (FiniteTensor.external ρ).IsSemisimpleRepresentation := by
  classical
  let t (j : ∀ i, Fin (d i)) i := (W i (j i)).toRepresentation
  let incl (j : ∀ i, Fin (d i)) (i : I) : (t j i).IntertwiningMap (ρ i) :=
    { toLinearMap := (W i (j i)).toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  let F (j : ∀ i, Fin (d i)) := FiniteTensor.externalMap (incl j)
  let S : Subrepresentation (FiniteTensor.external ρ) := ⨆ j, (F j).range
  have hfin : ∀ j (i : I), IsAdmissible (t j i) := fun j i =>
    isAdmissible_of_injective (incl j i) Subtype.val_injective (hρ i)
  have hsemi (j : ∀ i, Fin (d i)) : (F j).range.toRepresentation.IsSemisimpleRepresentation := by
    let _ : ∀ i : I, (t j i).IsIrreducible := fun i => hirr i (j i)
    apply CompactCoefficientClass.isSemisimpleRepresentation_range _ (F j)
    apply Classification.isSemisimpleRepresentation_of_isIrreducible
    exact FiniteTensor.isIrreducible_external (t j) (fun i f =>
      ExistsUnique.exists (admissibleSchur_scalarEndomorphism (t j i) (hfin j i) (hirr i (j i)) f))
  have hS : S = ⊤ := by
    apply le_antisymm le_top
    change (⊤ : Submodule ℂ (PiTensorProduct ℂ V)) ≤ S.toSubmodule
    rw [← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hv (i : I) : v i ∈ ⨆ j ∈ (Finset.univ : Finset (Fin (d i))), (W i j).toSubmodule := by
      simpa only [Finset.mem_univ, iSup_pos, hspan] using
        (show v i ∈ (⊤ : Submodule ℂ (V i)) from trivial)
    choose w hw using fun i => (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp (hv i)
    have heq : v = fun i => ∑ j, ((w i j : (W i j).toSubmodule) : V i) := funext fun i => (hw i).symm
    rw [heq, MultilinearMap.map_sum]
    refine Submodule.sum_mem S.toSubmodule fun j _ => ?_
    apply (le_iSup (fun j => (F j).range) j : _ ≤ S)
    exact ⟨PiTensorProduct.tprod ℂ (fun i => w i (j i)),
      FiniteTensor.externalMap_tprod (incl j) (fun i => w i (j i))⟩
  have htop : (⊤ : Subrepresentation (FiniteTensor.external ρ)).toRepresentation.IsSemisimpleRepresentation :=
    hS ▸ CompactCoefficientClass.isSemisimpleRepresentation_iSup (fun j => (F j).range) hsemi
  have ht := (CompactCoefficientClass.isSemisimpleRepresentation_subrepresentation_iff _).mp htop
  rw [show (⊤ : Subrepresentation (FiniteTensor.external ρ)).asSubmodule = ⊤ from
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := FiniteTensor.external ρ)).map_top] at ht
  let Q := ℂ[(i : I) → G i]
  let M := (FiniteTensor.external ρ).asModule
  let _ : IsSemisimpleModule Q (⊤ : Submodule Q M) := ht
  let iso : (⊤ : Submodule Q M) ≃ₗ[Q] M := Submodule.topEquiv
  exact (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    (IsSemisimpleModule.congr (R := Q) (M := ↥(⊤ : Submodule Q M)) (N := M) iso.symm)

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uF uA v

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

local notation "σᵢ" => twistedBlockCocycle B κ H c

/-- The factorwise smooth dual in the inverse genuine category. -/
def kpBlockContragredient
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, v} (inl (σᵢ i)) ε) (i : Fin B.length) :
    letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, v} (inl (σᵢ i)) ε.inverse :=
  letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
  letI := (Dᵢ i).isTopologicalGroup
  (π i).contragredient

include he in
private theorem blockPower_compactOpenCofinal (i : Fin B.length) :
    letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    CompactOpenCofinal (powerFactorPreimage B e κ H c i) := by
  let _ : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
  let _ : LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let _ : LocallyCompactSpace (σᵢ i).Extension := (Dᵢ i).locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear (B.size i) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (B.size i)
  let _ : NonarchimedeanGroup (σᵢ i).Extension := (Dᵢ i).nonarchimedeanGroup
  exact Aubert.General.compactOpenCofinal_of_isClosed
    (blockPowerOpenSubgroup B e he κ H c Dᵢ i).isClosed

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The smooth dual of the restricted block tensor is the restricted tensor of the smooth duals. -/
def coveredLeviBlockPowerTensorContragredientIso
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, v} (inl (σᵢ i)) ε)
    (ha : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      (π i).obj.IsAdmissible) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    (coveredLeviBlockPowerTensor B e σ he D ε.inverse κ H c m hexp Dᵢ hB
      (kpBlockContragredient B ε κ H c Dᵢ π)).obj ≅
      (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.contragredient := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  letI : ∀ i : Fin B.length, IsTopologicalGroup (powerFactorPreimage B e κ H c i) := fun i => by
    letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    letI : IsTopologicalGroup (σᵢ i).Extension := (Dᵢ i).isTopologicalGroup
    exact inferInstanceAs (IsTopologicalGroup (powerFactorPreimage B e κ H c i))
  let πv := kpBlockContragredient B ε κ H c Dᵢ π
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  let Vv := fun i => (blockPowerRestriction B e ε.inverse κ H c Dᵢ i).obj (πv i)
  let T := (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj
  let Tv := (coveredLeviBlockPowerTensor B e σ he D ε.inverse κ H c m hexp Dᵢ hB πv).obj
  let ρ := fun i => (V i).obj.representation
  let ρv := fun i => (Vv i).obj.representation
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let j := coveredLeviPowerEquivContinuous B e σ D
  let q := j.toMonoidHom.comp p.projection
  have hq := localAmbientPowerPresentation_isOpenQuotientMap B e κ H c σ m hexp he D Dᵢ hB
  have hqs : Function.Surjective q := j.surjective.comp p.surjective
  have hT : T.representation.comp q = FiniteTensor.external ρ :=
    MonoidHom.ext (coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V)
  have hTv : Tv.representation.comp q = FiniteTensor.external ρv :=
    MonoidHom.ext (coveredLeviPowerTensor_projection B e σ he D ε.inverse κ H c m hexp Dᵢ hB Vv)
  have hV (i : Fin B.length) : IsAdmissible (ρ i) := by
    let _ : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    exact Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (π i).obj (ha i)
      (blockPowerOpenSubgroup B e he κ H c Dᵢ i)
  let ei (i : Fin B.length) : (ρv i).Equiv (smoothContragredient (ρ i)) := by
    letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    letI := (Dᵢ i).isTopologicalGroup
    exact smoothContragredientRestrictOpenEquiv (π i).obj.representation
      (blockPowerOpenSubgroup B e he κ H c Dᵢ i)
  have hbij : Function.Bijective (FiniteTensor.smoothDualTensorMap ρ) :=
    ⟨FiniteTensor.smoothDualTensorInjectivity (Fin B.length) _ _ ρ,
      FiniteTensor.smoothDualTensorMap_surjective ρ hV (blockPower_compactOpenCofinal B e he κ H c Dᵢ)⟩
  let E := Representation.Equiv.mk (LinearEquiv.ofBijective _ hbij)
    (FiniteTensor.smoothDualTensorIntertwiner ρ).isIntertwining'
  let U := (equivOfRepresentationEq hTv).trans ((FiniteTensorFiltration.externalCongr ei).trans E)
  let W := (contragredientPullbackEquiv T.representation q
    (j.continuous.comp hq.continuous) (j.isOpenMap.comp hq.isOpenMap)).trans
      (smoothContragredientEquiv (equivOfRepresentationEq hT).symm)
  let eqv := U.trans W.symm
  exact SmoothRep.mkIso (Representation.Equiv.mk eqv.toLinearEquiv (fun g => by
    obtain ⟨x, rfl⟩ := hqs g
    exact eqv.isIntertwining' x))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coveredLeviBlockPowerTensor_isSemisimple
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, v} (inl (σᵢ i)) ε)
    (ha : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      (π i).obj.IsAdmissible)
    (hi : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      (π i).obj.IsIrreducible) :
    letI : TopologicalSpace σ.Extension := D.topology
    (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation.IsSemisimpleRepresentation := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  let ρ := fun i => (V i).obj.representation
  let T := (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj
  have hs (i : Fin B.length) : ∃ (d : ℕ) (W : Fin d → Subrepresentation (ρ i)),
      (∀ j, (W j).toRepresentation.IsIrreducible) ∧ (⨆ j, (W j).toSubmodule) = ⊤ := by
    let _ : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    let N := powerFactorPreimage B e κ H c i
    let _ : N.Normal := inferInstanceAs
      (((determinantPowerSubgroup e (B.size i) F).comap (projection (σᵢ i))).Normal)
    let _ : (determinantPowerSubgroup e (B.size i) F).FiniteIndex :=
      determinantPowerSubgroup_finiteIndex e he (B.size i)
    let _ : N.FiniteIndex := inferInstanceAs
      (((determinantPowerSubgroup e (B.size i) F).comap (projection (σᵢ i))).FiniteIndex)
    obtain ⟨d, W, hW, htop⟩ := FiniteIndexRestriction.exists_finite_atoms (π i).obj.representation N (hi i)
    exact ⟨d, W, fun j => FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hW j), htop⟩
  choose d W hW hspan using hs
  have hV (i : Fin B.length) : IsAdmissible (ρ i) := by
    let _ : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    exact Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (π i).obj (ha i)
      (blockPowerOpenSubgroup B e he κ H c Dᵢ i)
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let j := coveredLeviPowerEquiv B e σ
  have hrange : Set.range T.representation = Set.range (FiniteTensor.external ρ) := by
    have heq := coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨x, hx⟩ := (j.surjective.comp p.surjective) g
      change j (p.projection x) = g at hx
      exact ⟨x, (heq x).symm.trans (congrArg T.representation hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨j (p.projection x), heq x⟩
  exact (Weil.FiniteIndexRestrictionSemisimplicity.isSemisimpleRepresentation_iff_of_range_eq
    _ _ hrange).mpr (isSemisimple_external_of_irreducible_span ρ hV d W hW hspan)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A metaplectic tensor product of admissible irreducible factors dualizes to the tensor
product of their contragredients with inverse ambient central character. -/
theorem IsGenuineMetaplecticTensorProduct.contragredient
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, v} (inl (σᵢ i)) ε)
    (ha : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      (π i).obj.IsAdmissible)
    (hi : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      (π i).obj.IsIrreducible)
    {ω : Subgroup.center σ.Extension →* ℂˣ}
    {τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, v} (leviPreimageCoefficientInclusion B σ) ε}
    (hτ : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    IsGenuineMetaplecticTensorProduct B e σ he D ε.inverse κ H c m hexp Dᵢ hB
      (kpBlockContragredient B ε κ H c Dᵢ π) ω⁻¹ τ.contragredient := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : T2Space F := LocalFieldTopology.t2Space F
  let N := coveredLeviPowerOpenSubgroup B e σ he D
  have : N.toSubgroup.Normal := inferInstanceAs ((coveredLeviPowerSubgroup B e σ).Normal)
  have : N.toSubgroup.FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B e σ he
  let T := (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj
  have hLevi : IsClosed (leviPreimage B σ : Set σ.Extension) :=
    (B.isClosed_leviSubgroup F).preimage D.continuous_projection
  let _ : LocallyCompactSpace (leviPreimage B σ) := hLevi.locallyCompactSpace
  have hG : CompactOpenCofinal (leviPreimage B σ) :=
    Aubert.General.compactOpenCofinal_of_isClosed hLevi
  have hA := IsGenuineMetaplecticTensorProduct.isAdmissible B e σ he D ε κ H c m hexp Dᵢ hB π ha hτ
  obtain ⟨hirr, hcenter, f, x, hx⟩ := hτ
  refine ⟨(SmoothRep.isIrreducible_contragredient_iff hG τ.obj hA).mpr hirr, ?_, ?_⟩
  · intro z ℓ
    change SmoothDual τ.obj.representation at ℓ
    let ι : Subgroup.center σ.Extension →* leviPreimage B σ := Subgroup.inclusion (center_le_leviPreimage B σ)
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    change ℓ.val (τ.obj.representation (ι z)⁻¹ w) = (ω⁻¹ z : ℂ) • ℓ.val w
    have h : τ.obj.representation (ι z⁻¹) w = (ω z⁻¹ : ℂ) • w := hcenter z⁻¹ w
    rw [← map_inv ι, h, map_smul, map_inv, MonoidHom.inv_apply]
  · have hT := coveredLeviBlockPowerTensor_isSemisimple B e σ he D ε κ H c m hexp Dᵢ hB π ha hi
    have ht := FiniteIndexRestriction.isSemisimpleRepresentation_comp τ.obj.representation N.toSubgroup hirr
    obtain ⟨g, y, hy⟩ := exists_reverse_intertwiner hT ht (SmoothRep.hom f) x hx
    have hTN : CompactOpenCofinal N.toSubgroup :=
      Aubert.General.compactOpenCofinal_of_isClosed N.isClosed
    obtain ⟨ℓ, hℓ⟩ := exists_smoothDual_apply_ne_zero_of_compact_cofinal hTN T.representation T.isSmooth hy
    let E := coveredLeviBlockPowerTensorContragredientIso B e σ he D ε κ H c m hexp Dᵢ hB π ha
    let R := smoothContragredientRestrictOpenEquiv τ.obj.representation N
    let Φ := R.symm.toIntertwiningMap.comp ((contragredientMap g).comp (SmoothRep.hom E.hom))
    refine ⟨SmoothRep.ofHom Φ, SmoothRep.hom E.inv ℓ, ?_⟩
    intro hzero
    apply hℓ
    have hh := congrArg (fun t : SmoothDual τ.obj.representation => t.val y) hzero
    change (contragredientMap g (SmoothRep.hom E.hom (SmoothRep.hom E.inv ℓ))).val y = 0 at hh
    have hE : SmoothRep.hom E.hom (SmoothRep.hom E.inv ℓ) = ℓ := by
      change SmoothRep.hom (E.inv ≫ E.hom) ℓ = ℓ
      rw [E.inv_hom_id]
      rfl
    rw [hE] at hh
    exact hh

end Langlands.KazhdanPatterson
