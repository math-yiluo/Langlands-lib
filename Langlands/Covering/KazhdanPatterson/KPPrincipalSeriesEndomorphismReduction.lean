import Langlands.Covering.KazhdanPatterson.KPLeviReductionEndomorphism
import Langlands.Covering.KazhdanPatterson.KPStandardPosition
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesQuotientJacquetProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomProof
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.CommutatorTwistModel
import Langlands.Representation.Schur.TwistedHom

/-! # Endomorphisms of genuine principal series, assuming Weyl-translate isomorphisms

This module reduces `KPPrincipalSeriesEndomorphismStatement` to
`KPPrincipalSeriesWeylTranslateStatement`. A Weyl translate puts the coordinate characters of the
central character in standard position. There the stabilizer is the Weyl group of a standard
Levi `L`, and the endomorphisms are computed by the Levi reduction of
`KPLeviReductionEndomorphism` and the block case of `KPBlockCaseEndomorphism`. -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

section Transport

variable {k H G V W : Type*} [Field k] [Monoid H] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Intertwiners between pullbacks along a surjective homomorphism are the intertwiners of the
original representations. -/
def intertwiningMapCompEquiv (f : H →* G) (hf : Function.Surjective f)
    (ρ : Representation k G V) (τ : Representation k G W) :
    Representation.IntertwiningMap (ρ.comp f) (τ.comp f) ≃ₗ[k] ρ.IntertwiningMap τ where
  toFun φ :=
    { toLinearMap := φ.toLinearMap
      isIntertwining' := fun g => by
        obtain ⟨h, rfl⟩ := hf g
        exact φ.isIntertwining' h }
  invFun φ :=
    { toLinearMap := φ.toLinearMap
      isIntertwining' := fun h => φ.isIntertwining' (f h) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Transport

section TorusInduction

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear (BlockShape)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)

include hA hσ hskew hrad in
/-- Induction of a nonzero block-case torus representation to the whole cover has one-dimensional
endomorphisms, when the stabilizer of the power-section character is the Weyl group of `L`. -/
theorem kpLeviInduction_univ_rank_eq_one (ε : rootsOfUnity n F →* ℂˣ)
    (hε : Function.Injective ε) (L : Finset (Fin (r - 1)))
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ ∅)) [Module.Finite ℂ τ] [Nontrivial τ]
    (hgen : letI : TopologicalSpace σ.Extension := D.topology
      ∀ a, τ.representation ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ = (ε a : ℂ) • LinearMap.id)
    (χ : (Fin r → Fˣ) →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, τ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ d : ℂ) • LinearMap.id)
    (hχL : ∀ w ∈ Geometric.blockWeyl (kpRootShape r L), ∀ d : Fin r → Fˣ, χ (d ∘ w) = χ d)
    (hroot : ∀ t ∈ L, ∀ η, χ (kpRootDiagonal (rootLow t) (rootHigh t) η) = 1)
    (hconj : letI : TopologicalSpace σ.Extension := D.topology
      ∀ w ∈ Geometric.blockWeyl (kpRootShape r L),
      ∀ hg : (∀ x : σ.Extension, x ∈ kpStandardLevi σ ∅ ↔
          (kpPermutationLift σ w)⁻¹ * x * kpPermutationLift σ w ∈ kpStandardLevi σ ∅),
        Nonempty ((Aubert.General.conjugationFunctor (kpPermutationLift σ w) hg).obj τ ≅ τ))
    (hτ : letI : TopologicalSpace σ.Extension := D.topology
      Module.rank ℂ (τ.representation.IntertwiningMap τ.representation) ≤ 1)
    (hstab : ∀ w : Equiv.Perm (Fin r), (∀ d : Fin r → Fˣ, χ (d ∘ w) = χ d) →
      w ∈ Geometric.blockWeyl (kpRootShape r L)) :
    letI : TopologicalSpace σ.Extension := D.topology
    Module.rank ℂ (((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset Finset.univ)).obj
        τ).representation.IntertwiningMap
      ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset Finset.univ)).obj
        τ).representation) = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  refine le_antisymm (kpLeviReduction_rank_le_one σ hn D H c hA hσ L τ χ hχ hstab
    (kpBlockCase_rank_le_one σ hn D H c hA hσ hskew hrad ε hε L τ hgen χ hχ hχL hroot hconj hτ))
    ?_
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  have hU := (kpStandardUnipotent_isClosed σ D hn ∅).preimage
    (continuous_subtype_val (p := fun x => x ∈ kpStandardLevi σ Finset.univ))
  have hτ' : Nontrivial ((SmoothRep.pullbackFunctor (Aubert.General.subgroupOfContinuousEquiv
      (kpStandardLevi_mono σ (Finset.empty_subset Finset.univ)))).obj τ) := by
    change Nontrivial τ
    infer_instance
  have hnt : Nontrivial ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset Finset.univ)).obj
      τ) :=
    Aubert.General.nontrivial_normalizedInduction
      (kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.empty_subset Finset.univ)) hU
      (continuous_kpStandardProjection_subgroupOf σ D hn (Finset.empty_subset Finset.univ)) _
  obtain ⟨v, hv⟩ := exists_ne (0 : (kpLeviInduction.{u, u} σ D hn
    (Finset.empty_subset Finset.univ)).obj τ)
  refine Cardinal.one_le_iff_pos.mpr (rank_pos_iff_exists_ne_zero.mpr
    ⟨Representation.IntertwiningMap.id _, fun h => hv ?_⟩)
  exact congrArg (fun φ : Representation.IntertwiningMap _ _ => φ v) h

include hA hσ hskew hrad in
/-- The same statement for the genuine normalized induction from the covered torus to the cover,
for any block shape equal to the shape of the empty root set. -/
theorem rank_kpNormalizedInduction_eq_one {B : BlockShape r} (hB : kpRootShape r ∅ = B)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) [Module.Finite ℂ τ.obj]
    [Nontrivial τ.obj] (L : Finset (Fin (r - 1))) (χ : (Fin r → Fˣ) →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (d : Fin r → Fˣ) (hd : sectionMap σ (diagonalUnits (d ^ n)) ∈ leviPreimage B σ),
        τ.obj.representation ⟨_, hd⟩ = (χ d : ℂ) • LinearMap.id)
    (hχL : ∀ w ∈ Geometric.blockWeyl (kpRootShape r L), ∀ d : Fin r → Fˣ, χ (d ∘ w) = χ d)
    (hroot : ∀ t ∈ L, ∀ η, χ (kpRootDiagonal (rootLow t) (rootHigh t) η) = 1)
    (hconj : letI : TopologicalSpace σ.Extension := D.topology
      ∀ w ∈ Geometric.blockWeyl (kpRootShape r L),
      ∀ hg : (∀ x : σ.Extension, x ∈ leviPreimage B σ ↔
          (kpPermutationLift σ w)⁻¹ * x * kpPermutationLift σ w ∈ leviPreimage B σ),
        Nonempty ((Aubert.General.conjugationFunctor (kpPermutationLift σ w) hg).obj
          τ.obj ≅ τ.obj))
    (hτ : letI : TopologicalSpace σ.Extension := D.topology
      Module.rank ℂ (τ.obj.representation.IntertwiningMap τ.obj.representation) ≤ 1)
    (hstab : ∀ w : Equiv.Perm (Fin r), (∀ d : Fin r → Fˣ, χ (d ∘ w) = χ d) →
      w ∈ Geometric.blockWeyl (kpRootShape r L)) :
    letI : TopologicalSpace σ.Extension := D.topology
    Module.rank ℂ (((kpNormalizedInduction.{u, u} σ D hn ε B).obj τ).obj ⟶
      ((kpNormalizedInduction.{u, u} σ D hn ε B).obj τ).obj) = 1 := by
  subst hB
  let : TopologicalSpace σ.Extension := D.topology
  have hgen : ∀ a, τ.obj.representation ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ =
      (ε.val a : ℂ) • LinearMap.id := fun a =>
    LinearMap.ext fun v => τ.property a v
  have h1 := kpLeviInduction_univ_rank_eq_one σ hn D H c hA hσ hskew hrad ε.val ε.property L
    τ.obj hgen χ (fun d => hχ d _) hχL hroot hconj hτ hstab
  let PS := ((kpNormalizedInduction.{u, u} σ D hn ε (kpRootShape r ∅)).obj τ).obj
  let e := kpAmbientInductionIso σ D hn ε ∅ τ
  rw [(Aubert.General.homIntertwiningEquiv PS PS).rank_eq,
    ← (intertwiningMapCompEquiv (kpStandardLeviUnivEquiv σ D).toMonoidHom
      (kpStandardLeviUnivEquiv σ D).surjective PS.representation PS.representation).rank_eq]
  change Module.rank ℂ ((SmoothRep.pullback (kpStandardLeviUnivEquiv σ D)
      PS).representation.IntertwiningMap
    (SmoothRep.pullback (kpStandardLeviUnivEquiv σ D) PS).representation) = 1
  rw [(CentralCharacterSplitting.intertwiningMapCongrLeft (SmoothRep.equivOfIso e)).rank_eq,
    (intertwiningMapCongrRight _ (SmoothRep.equivOfIso e)).rank_eq]
  exact h1

end TorusInduction

section StoneVonNeumann

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear (BlockShape permutation)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  {Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ)}
  (hΩ : GroupTheory.IsMaximalCommutative Ω) (θ : Ω →* ℂˣ)
  (hθ : ∀ a, θ ⟨_, hΩ.center_le
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)⟩ = ε.val a)

include hn in
/-- The torus representation induced from a continuous genuine character of a maximal abelian
subgroup is irreducible, finite-dimensional, has one-dimensional endomorphisms, and its centre
acts through the character. -/
theorem genuineTorusInduction_properties
    (hθc : letI : TopologicalSpace σ.Extension := D.topology
      Continuous θ) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((genuineTorusInduction σ D ε Ω (fun a => hΩ.center_le
        (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)) θ hθ).obj
        ).representation.IsIrreducible ∧
      Module.Finite ℂ (genuineTorusInduction σ D ε Ω (fun a => hΩ.center_le
        (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)) θ hθ).obj ∧
      (∀ (z : leviPreimage (BlockShape.singletons r) σ)
        (hz : z ∈ Subgroup.center (leviPreimage (BlockShape.singletons r) σ)) v,
        ((genuineTorusInduction σ D ε Ω (fun a => hΩ.center_le
          (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)) θ
          hθ).obj).representation z v = (θ ⟨z, hΩ.center_le hz⟩ : ℂ) • v) ∧
      Module.rank ℂ (((genuineTorusInduction σ D ε Ω (fun a => hΩ.center_le
          (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)) θ
          hθ).obj).representation.IntertwiningMap
        ((genuineTorusInduction σ D ε Ω (fun a => hΩ.center_le
          (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)) θ
          hθ).obj).representation) = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M :=
    subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  let hΩι := fun a => hΩ.center_le
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  let hLag := isLagrangian_of_isMaximalCommutative σ hΩ
  have hθ₁ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε hΩι θ hθ
    (hN.le_of_isLagrangian hLag)
  let τ := (genuineTorusInduction σ D ε Ω hΩι θ hθ).obj
  have hirr : τ.representation.IsIrreducible :=
    isIrreducible_smoothInduced_lagrangian hN hLag θ hθ₁ hθc
  have hfin : Module.Finite ℂ τ := finiteDimensional_smoothInduced_lagrangian hN hLag θ
  have hcen : ∀ (z : M) (hz : z ∈ Subgroup.center M) v,
      τ.representation z v = (θ ⟨z, hΩ.center_le hz⟩ : ℂ) • v := fun z hz v =>
    smoothInduced_lagrangian_apply_of_mem_center hLag θ hz v
  exact ⟨hirr, hfin, hcen,
    rank_intertwiningMap_smoothInduced hN hLag θ hθ₁ hθc τ.representation hirr hcen⟩

include hn in
/-- **Stone–von Neumann.** If a lift `g` of a permutation matrix fixes the central character of
the induced torus representation, the conjugate of the representation by `g` is isomorphic to
it. -/
theorem genuineTorusInduction_conj_iso
    (hθc : letI : TopologicalSpace σ.Extension := D.topology
      Continuous θ)
    {g : σ.Extension} {w : Equiv.Perm (Fin r)} (hgw : projection σ g = permutation r F w)
    (hfix : kpWeylTwist σ hgw (θ.comp (Subgroup.inclusion hΩ.center_le)) =
      θ.comp (Subgroup.inclusion hΩ.center_le))
    (hg : ∀ x : σ.Extension, x ∈ leviPreimage (BlockShape.singletons r) σ ↔
      g⁻¹ * x * g ∈ leviPreimage (BlockShape.singletons r) σ) :
    letI : TopologicalSpace σ.Extension := D.topology
    Nonempty ((Aubert.General.conjugationFunctor g hg).obj
        (genuineTorusInduction σ D ε Ω (fun a => hΩ.center_le
          (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)) θ hθ).obj ≅
      (genuineTorusInduction σ D ε Ω (fun a => hΩ.center_le
          (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)) θ hθ).obj) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M :=
    subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  let hΩι := fun a => hΩ.center_le
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  let hLag := isLagrangian_of_isMaximalCommutative σ hΩ
  have hθ₁ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε hΩι θ hθ
    (hN.le_of_isLagrangian hLag)
  let τ := (genuineTorusInduction σ D ε Ω hΩι θ hθ).obj
  obtain ⟨hirr, -, hcen, -⟩ := genuineTorusInduction_properties σ hn D ε hΩ θ hθ hθc
  let c : M →* M := (Aubert.General.conjugationEquiv g hg).toMonoidHom
  have hc : Function.Surjective c := (Aubert.General.conjugationEquiv g hg).surjective
  let π := ((Aubert.General.conjugationFunctor g hg).obj τ).representation
  have hπi : π.IsIrreducible :=
    CuspidalSupport.isIrreducible_comp_of_surjective τ.representation (hρ := hirr) c hc
  have hπ : ∀ (z : M) (hz : z ∈ Subgroup.center M) (v : τ),
      π z v = (θ ⟨z, hLag.center_le hz⟩ : ℂ) • v := by
    intro z hz v
    have hcz : Aubert.General.conjugationEquiv g hg z = torusPermutationConj σ hgw z :=
      Subtype.ext rfl
    have hmem : torusPermutationConj σ hgw z ∈ Subgroup.center M :=
      (Subgroup.centerCongr (torusPermutationConj σ hgw) ⟨z, hz⟩).property
    change τ.representation (Aubert.General.conjugationEquiv g hg z) v = _
    rw [hcz, hcen _ hmem v]
    have h2 := DFunLike.congr_fun hfix ⟨z, hz⟩
    rw [kpWeylTwist_apply, MonoidHom.comp_apply, MonoidHom.comp_apply] at h2
    have e1 : (⟨torusPermutationConj σ hgw z, hΩ.center_le hmem⟩ : Ω) =
        Subgroup.inclusion hΩ.center_le
          (Subgroup.centerCongr (torusPermutationConj σ hgw) ⟨z, hz⟩) := Subtype.ext rfl
    have e2 : (⟨z, hLag.center_le hz⟩ : Ω) = Subgroup.inclusion hΩ.center_le ⟨z, hz⟩ :=
      Subtype.ext rfl
    rw [e1, e2, h2]
  have hrank : Module.rank ℂ (π.IntertwiningMap τ.representation) = 1 :=
    rank_intertwiningMap_smoothInduced hN hLag θ hθ₁ hθc π hπi hπ
  obtain ⟨f, hf⟩ : ∃ f : π.IntertwiningMap τ.representation, f ≠ 0 :=
    rank_pos_iff_exists_ne_zero.mp (by rw [hrank]; exact zero_lt_one)
  have : π.IsIrreducible := hπi
  have : τ.representation.IsIrreducible := hirr
  have hbij := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  exact ⟨SmoothRep.mkIso (f.ofBijective hbij)⟩

end StoneVonNeumann

section CentralCharacters

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear (BlockShape permutation)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ))

include hn in
/-- A continuous character of the centre of the covered torus extends to a continuous character of
any maximal abelian subgroup: the centre has finite index and is closed, hence open. -/
theorem exists_continuous_extension_of_center
    {Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ)}
    (hΩ : GroupTheory.IsMaximalCommutative Ω)
    (θ₀ : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ)
    (hθ₀ : letI : TopologicalSpace σ.Extension := D.topology
      Continuous θ₀) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ θ : Ω →* ℂˣ, Continuous θ ∧ θ.comp (Subgroup.inclusion hΩ.center_le) = θ₀ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space σ.Extension := D.t2Space
  let M := leviPreimage (BlockShape.singletons r) σ
  let N : Subgroup Ω := (Subgroup.center M).comap Ω.subtype
  let eN : N →* Subgroup.center M :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hcomm := hΩ.isMulCommutative
  obtain ⟨ψ, hψN, -⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ) (⊥ : Subgroup Ω) N
    (fun g h => by
      rw [Subgroup.mem_bot, hcomm.is_comm.comm g h]
      group)
    (θ₀.comp eN) (fun x hx => by
      rw [Subgroup.mem_bot] at hx
      have hx1 : x = 1 := Subtype.ext hx
      rw [hx1, map_one])
  refine ⟨ψ, ?_, MonoidHom.ext fun z => hψN ⟨Subgroup.inclusion hΩ.center_le z, z.2⟩⟩
  have hcl : IsClosed ((Subgroup.center M : Subgroup M) : Set M) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : Finite (M ⧸ Subgroup.center M) := finite_quotient_center_leviPreimage_singletons σ hn
  have : (Subgroup.center M).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hZopen : IsOpen ((Subgroup.center M : Subgroup M) : Set M) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl
  have hNopen : IsOpen (N : Set Ω) := hZopen.preimage continuous_subtype_val
  refine continuous_of_continuousAt_one ψ ?_
  have hcont : ContinuousOn ψ N := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (N : Set Ω).domRestrict ψ = fun x : N => θ₀ (eN x) := funext fun x => hψN x
    rw [heq]
    exact hθ₀.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  exact hcont.continuousAt (hNopen.mem_nhds N.one_mem)

/-- The Weyl twist of a continuous central character is continuous. -/
theorem continuous_kpWeylTwist {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = permutation r F w)
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ)
    (hω : letI : TopologicalSpace σ.Extension := D.topology
      Continuous ω) :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpWeylTwist σ hg ω) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  refine hω.comp ?_
  apply continuous_induced_rng.2
  apply continuous_induced_rng.2
  change Continuous (fun z : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) =>
    g⁻¹ * (((z : leviPreimage (BlockShape.singletons r) σ)) : σ.Extension) * g)
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
    continuous_const

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The coordinate characters of a Weyl twist are the permuted coordinate characters. -/
theorem kpCoordinatePowerCharacter_kpWeylTwist {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = permutation r F w)
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ) (i : Fin r) :
    kpCoordinatePowerCharacter σ H c n hA hσ (kpWeylTwist σ hg ω) i =
      kpCoordinatePowerCharacter σ H c n hA hσ ω (w⁻¹ i) := by
  refine MonoidHom.ext fun a => ?_
  rw [kpCoordinatePowerCharacter_apply, kpWeylTwist_kpTorusPowerSection, Pi.mulSingle_comp_equiv]
  rfl

end CentralCharacters

section Hilbert

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] (H : Fˣ →* Fˣ →* rootsOfUnity n F)

/-- The Hilbert symbol and its inverse are skew, and their left radical is the group of `n`-th
powers. -/
theorem kpHilbertSymbol_laws (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) :
    (∀ a b, H b a = (H a b)⁻¹) ∧ (∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ w : Fˣ, w ^ n = a) := by
  let s := KTheory.hilbertNormResiduePairing hζ
  have hskew (a b : Fˣ) : s b a = (s a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  have hrad (a : Fˣ) : (∀ b, s a b = 1) ↔ ∃ w : Fˣ, w ^ n = a := by
    constructor
    · intro ha
      let q := KTheory.pairingOnUnitPowerQuotient n s
      have hq : Function.Injective q := (KTheory.hilbertNormResidue_localLaws hζ).2.1
      have hqa : q (a : GaloisCohomology.UnitsModPow F n) = 1 :=
        QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun b => ha b)
      exact GaloisCohomology.mem_unitsPow.mp ((QuotientGroup.eq_one_iff a).mp ((map_eq_one_iff q hq).mp hqa))
    · rintro ⟨w, rfl⟩ b
      rw [map_pow, MonoidHom.pow_apply]
      exact Subtype.ext (s w b).property
  rcases hH with rfl | rfl
  · exact ⟨hskew, hrad⟩
  · exact ⟨fun a b => congrArg Inv.inv (hskew a b), fun a => by
      simpa only [s, MonoidHom.inv_apply, inv_eq_one] using hrad a⟩

end Hilbert

section Main

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear (BlockShape permutation)

universe u

set_option maxHeartbeats 1600000 in
/-- **Reduction.** The Weyl-translate isomorphisms of genuine principal series imply that, under
the root condition, every genuine principal series has a one-dimensional space of
endomorphisms. -/
theorem kpPrincipalSeriesEndomorphism_of_weylTranslate
    (hWT : KPPrincipalSeriesWeylTranslateStatement.{u}) :
    KPPrincipalSeriesEndomorphismStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hr hA σ hσ D ε Ω hΩ ω'
  dsimp only
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hcont hω hroot
  obtain ⟨hskew, hrad⟩ := kpHilbertSymbol_laws H hζ hH
  let M := leviPreimage (BlockShape.singletons r) σ
  let hΩι := fun a => hΩ.center_le
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
  let ω := ω'.comp (Subgroup.inclusion hΩ.center_le)
  -- standard position of the coordinate characters
  let μ : Fin r → (Fˣ →* ℂˣ) := fun i => kpCoordinatePowerCharacter σ H c n hA hσ ω i
  obtain ⟨w₀, hw₀⟩ := exists_perm_isIntervalValued μ
  let g := kpPermutationLift σ w₀⁻¹
  have hg : projection σ g = permutation r F w₀⁻¹ := projection_kpPermutationLift σ w₀⁻¹
  let ω₂ := kpWeylTwist σ hg ω
  let μ₂ : Fin r → (Fˣ →* ℂˣ) := fun i => kpCoordinatePowerCharacter σ H c n hA hσ ω₂ i
  have hμ₂ : μ₂ = μ ∘ w₀ := by
    funext i
    change kpCoordinatePowerCharacter σ H c n hA hσ (kpWeylTwist σ hg ω) i = μ (w₀ i)
    rw [kpCoordinatePowerCharacter_kpWeylTwist σ H c hA hσ hg ω i, inv_inv]
  have hμ₂int : IsIntervalValued μ₂ := by rw [hμ₂]; exact hw₀
  let L := equalValueRoots μ₂
  have hWL : ∀ v : Equiv.Perm (Fin r),
      v ∈ Geometric.blockWeyl (kpRootShape r L) ↔ ∀ i, μ₂ (v i) = μ₂ i := fun v =>
    ⟨fun hv i => (kpBlock_equalValueRoots_eq_iff hμ₂int _ _).mp (hv i),
      fun h i => (kpBlock_equalValueRoots_eq_iff hμ₂int _ _).mpr (h i)⟩
  let χ₂ : (Fin r → Fˣ) →* ℂˣ := ω₂.comp (kpTorusPowerSection σ H c n hA hσ)
  have hχL : ∀ v ∈ Geometric.blockWeyl (kpRootShape r L), ∀ d : Fin r → Fˣ,
      χ₂ (d ∘ v) = χ₂ d := fun v hv d =>
    kpTorusPowerSection_comp_permute_eq σ H c n hA hσ ω₂ v ((hWL v).mp hv) d
  have hroot₂ : ∀ t ∈ L, ∀ η, χ₂ (kpRootDiagonal (rootLow t) (rootHigh t) η) = 1 := by
    intro t ht η
    have h := (mem_equalValueRoots μ₂ t).mp ht
    change kpRootPowerCharacter σ H c n hA hσ ω₂ (rootLow t) (rootHigh t) η = 1
    rw [kpRootPowerCharacter_apply_eq_div]
    change μ₂ (rootLow t) η / μ₂ (rootHigh t) η = 1
    rw [h, div_self']
  have hstab : ∀ v : Equiv.Perm (Fin r), (∀ d : Fin r → Fˣ, χ₂ (d ∘ v) = χ₂ d) →
      v ∈ Geometric.blockWeyl (kpRootShape r L) := by
    intro v hv
    rw [hWL]
    intro i
    refine MonoidHom.ext fun a => ?_
    have h := hv (Pi.mulSingle (v i) a)
    rw [Pi.mulSingle_comp_equiv, Equiv.symm_apply_apply] at h
    exact h.symm
  -- a continuous genuine extension of the twisted central character
  have hωc : Continuous ω := hcont.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨θ, hθc, hθext⟩ := exists_continuous_extension_of_center σ hn D hΩ ω₂
    (continuous_kpWeylTwist σ D hg ω hωc)
  have hθgen : ∀ a, θ ⟨_, hΩι a⟩ = ε.val a := by
    intro a
    let ζ : Subgroup.center M :=
      ⟨leviPreimageCoefficientInclusion (BlockShape.singletons r) σ a,
        leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a⟩
    have h1 : θ (Subgroup.inclusion hΩ.center_le ζ) = ω₂ ζ := DFunLike.congr_fun hθext ζ
    have h2 : Subgroup.centerCongr (torusPermutationConj σ hg) ζ = ζ := by
      apply Subtype.ext
      apply Subtype.ext
      change g⁻¹ * inl σ a * g = inl σ a
      rw [mul_assoc, ← Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g, ← mul_assoc,
        inv_mul_cancel, one_mul]
    have h3 : ω₂ ζ = ω ζ := by
      change ω (Subgroup.centerCongr (torusPermutationConj σ hg) ζ) = ω ζ
      rw [h2]
    exact h1.trans (h3.trans (hω a))
  -- the Weyl translate
  obtain ⟨eWT⟩ := hWT F r n hζ hn H hH c hc ψ hψ hr D ε Ω hΩ ω' θ hcont hθc hω hθgen hroot
    w₀⁻¹ g hg hθext.symm
  rw [(Linear.homCongr ℂ eWT eWT).rank_eq]
  -- the torus representation of the translate
  obtain ⟨hirr, hfin, hcen, hrankτ⟩ := genuineTorusInduction_properties σ hn D ε hΩ θ hθgen hθc
  let τ := genuineTorusInduction σ D ε Ω hΩι θ hθgen
  have : Module.Finite ℂ τ.obj := hfin
  have : Nontrivial τ.obj := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    have : Subsingleton (τ.obj.representation.IntertwiningMap τ.obj.representation) :=
      ⟨fun φ₁ φ₂ => Representation.IntertwiningMap.ext
        (LinearMap.ext fun v => Subsingleton.elim _ _)⟩
    rw [rank_subsingleton'] at hrankτ
    exact zero_ne_one hrankτ
  have hχ : ∀ (d : Fin r → Fˣ) (hd : sectionMap σ (diagonalUnits (d ^ n)) ∈ M),
      τ.obj.representation ⟨_, hd⟩ = (χ₂ d : ℂ) • LinearMap.id := by
    intro d hd
    have hz : (⟨sectionMap σ (diagonalUnits (d ^ n)), hd⟩ : M) ∈ Subgroup.center M :=
      (kpTorusPowerSection σ H c n hA hσ d).property
    refine LinearMap.ext fun v => ?_
    rw [hcen _ hz v]
    have h1 : θ (Subgroup.inclusion hΩ.center_le (kpTorusPowerSection σ H c n hA hσ d)) =
        ω₂ (kpTorusPowerSection σ H c n hA hσ d) := DFunLike.congr_fun hθext _
    have e1 : (⟨⟨sectionMap σ (diagonalUnits (d ^ n)), hd⟩, hΩ.center_le hz⟩ : Ω) =
        Subgroup.inclusion hΩ.center_le (kpTorusPowerSection σ H c n hA hσ d) := Subtype.ext rfl
    rw [e1, h1]
    rfl
  have hconj : ∀ v ∈ Geometric.blockWeyl (kpRootShape r L),
      ∀ hg' : (∀ x : σ.Extension, x ∈ M ↔
          (kpPermutationLift σ v)⁻¹ * x * kpPermutationLift σ v ∈ M),
        Nonempty ((Aubert.General.conjugationFunctor (kpPermutationLift σ v) hg').obj
          τ.obj ≅ τ.obj) := by
    intro v hv hg'
    have hfix : kpWeylTwist σ (projection_kpPermutationLift σ v)
        (θ.comp (Subgroup.inclusion hΩ.center_le)) = θ.comp (Subgroup.inclusion hΩ.center_le) := by
      rw [hθext]
      exact (kpWeylTwist_eq_self_iff σ H c n hA hσ hn hskew hrad
        (projection_kpPermutationLift σ v) ω₂).mpr ((hWL v).mp hv)
    exact genuineTorusInduction_conj_iso σ hn D ε hΩ θ hθgen hθc
      (projection_kpPermutationLift σ v) hfix hg'
  exact rank_kpNormalizedInduction_eq_one σ hn D H c hA hσ hskew hrad (kpRootShape_empty r) ε τ L
    χ₂ hχ hχL hroot₂ hconj hrankτ.le hstab

end Main

end Langlands.KazhdanPatterson
