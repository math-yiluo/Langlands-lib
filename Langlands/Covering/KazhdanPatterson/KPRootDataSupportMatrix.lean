import Langlands.Covering.KazhdanPatterson.KPConjugateDataSupportMatrix
import Langlands.Covering.KazhdanPatterson.CoverCuspidalAssociates
import Langlands.Covering.KazhdanPatterson.CoverRootCombinatorics
import Langlands.Covering.KazhdanPatterson.KPLeviQuasicuspidalOfStandard
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Representation.Parabolic.FlattenedTensorOccurrences

/-! # Support matrices from two cuspidal data of the standard Levi family

The root-set form of `exists_isKPSupportMatrix_of_conjugateData`: the two data are a cuspidal
representation `ρ` of a covered standard Levi `M̃_{J₁}` into whose induction `τ` embeds, and its
conjugate `ᵍρ` by a lift `g` of a permutation `u`, into whose induction `τ` occurs as a
subquotient. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (blockIndex)
open NormalizedTwoCocycle.Extension (projection inl)
open Aubert.General (conjugationFunctor conjugationEquiv)

attribute [local instance] trivialCoefficientAction

universe u

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- Conjugation by an element of the cover preserves genuineness on covered Levis, because the
coefficients are central. -/
theorem genuineSmoothProperty_conjugationFunctor {C C' : BlockShape r} (g : σ.Extension)
    (hg : ∀ y : σ.Extension, y ∈ leviPreimage C' σ ↔ g⁻¹ * y * g ∈ leviPreimage C σ)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage C σ))
    (hA : letI := D.topology; genuineSmoothProperty (leviCoefficientInclusion σ C) ε A) :
    letI := D.topology
    genuineSmoothProperty (leviCoefficientInclusion σ C') ε ((conjugationFunctor g hg).obj A) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro a v
  change A.representation (conjugationEquiv g hg (leviCoefficientInclusion σ C' a)) v = _
  have h : conjugationEquiv g hg (leviCoefficientInclusion σ C' a) =
      leviCoefficientInclusion σ C a := by
    apply Subtype.ext
    change g⁻¹ * inl σ a * g = inl σ a
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g, ← mul_assoc,
      inv_mul_cancel, one_mul]
  rw [h]
  exact hA a v

set_option maxHeartbeats 1600000 in
/-- The relative Jacquet module of a genuine representation along a refinement is genuine. -/
theorem genuineSmoothProperty_refinedCoveredFineJacquet (B : BlockShape r)
    (S : Geometric.BlockRefinement B)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    genuineSmoothProperty (leviCoefficientInclusion σ (B.flatten S)) ε
      ((refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn).obj τ.obj) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro a w
  let z : Subgroup.center σ.Extension := ⟨inl σ a, σ.inl_mem_center a⟩
  have hc := refinedCoveredJacquet_center_smul B S σ D hn τ.obj z (ε.val a : ℂ) (τ.property a)
  let eJ := refinedCoveredJacquetCoinvariantEquiv B S σ D hn τ.obj
  have hi := LinearMap.congr_fun
    (eJ.toIntertwiningMap.isIntertwining' (refinedJacquetCenterElement B S σ z)) w
  apply eJ.injective
  exact hi.trans ((hc _).trans (eJ.toLinearEquiv.map_smul _ w).symm)

/-- Conjugation commutes with reading a representation of a covered standard Levi on the
covered Levi of a matching block shape. -/
def conjugationPullbackShapeIso {J₁ J₂ : Finset (Fin (r - 1))} {C₁ C₂ : BlockShape r}
    (h₁ : kpRootShape r J₁ = C₁) (h₂ : kpRootShape r J₂ = C₂) (g : σ.Extension)
    (hg : ∀ y : σ.Extension, y ∈ kpStandardLevi σ J₂ ↔ g⁻¹ * y * g ∈ kpStandardLevi σ J₁)
    (hg' : ∀ y : σ.Extension, y ∈ leviPreimage C₂ σ ↔ g⁻¹ * y * g ∈ leviPreimage C₁ σ)
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J₁)) :
    letI := D.topology
    (conjugationFunctor g hg').obj (SmoothRep.pullback (kpShapeLeviEquiv σ D J₁ h₁).symm ρ) ≅
      SmoothRep.pullback (kpShapeLeviEquiv σ D J₂ h₂).symm ((conjugationFunctor g hg).obj ρ) := by
  letI : TopologicalSpace σ.Extension := D.topology
  subst h₁ h₂
  exact SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ ρ) fun _ => rfl)

/-- Standard cuspidality is invariant under isomorphism. -/
theorem IsKPStandardCuspidal.of_iso {J : Finset (Fin (r - 1))}
    {ρ ρ' : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J)}
    (e : letI := D.topology; ρ ≅ ρ') (h : IsKPStandardCuspidal σ D hn J ρ) :
    IsKPStandardCuspidal σ D hn J ρ' := by
  let : TopologicalSpace σ.Extension := D.topology
  intro L hL
  have := h L hL
  let e' := (kpLeviJacquet.{u, u} σ D hn hL.subset).mapIso e
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := SmoothRep.hom_hom_surjective e' x
  obtain ⟨y', rfl⟩ := SmoothRep.hom_hom_surjective e' y
  rw [Subsingleton.elim x' y']

end Cover

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option maxHeartbeats 8000000 in
/-- **A support matrix from two cuspidal data of the standard Levi family.** Let `I` be the root
set of a nonempty block shape and `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` a metaplectic tensor product of
irreducible genuine representations on `M̃_I`. Let `ρ` be an irreducible cuspidal
representation of `M̃_{J₁}`, `J₁ ⊆ I`, with `τ ↪ i^I_{J₁} ρ`, and let `g` lie over the
permutation matrix of `u` with `M̃_{J₂} = g M̃_{J₁} g⁻¹`, `J₂ ⊆ I`, such that `τ` is a subquotient
of `i^I_{J₂}(ᵍρ)`. If `u` is increasing on every block of `I` and map data with cochain `1` exist
for all block shapes, then `π` has a support matrix, and if it is diagonal then `u` preserves the
blocks of `I`. -/
theorem exists_isKPSupportMatrix_of_rootData
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hmd : ∀ (s : ℕ) (C : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun k => K (C.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (C.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {I : Finset (Fin (r - 1))} (hB : 0 < (kpRootShape r I).length)
    (π : ∀ i : Fin (kpRootShape r I).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((kpRootShape r I).size i))
        (D ((kpRootShape r I).size i)).topology ε)
    (hπ : ∀ i, letI := (D ((kpRootShape r I).size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I) (fun i => K ((kpRootShape r I).size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) ((kpRootShape r I).leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (kpRootShape r I))
    (hτ : IsGenuineMetaplecticTensorProduct (kpRootShape r I) n (𝒢 r) hn (D r) ε
      (fun i => K ((kpRootShape r I).size i)) H c m hA
      (fun i => D ((kpRootShape r I).size i)) hB π ω τ)
    {J₁ J₂ : Finset (Fin (r - 1))} (hJ₁ : J₁ ⊆ I) (hJ₂ : J₂ ⊆ I)
    (ρ : letI := (D r).topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 r) J₁))
    (hρ : letI := (D r).topology; ρ.IsIrreducible)
    (hρc : IsKPStandardCuspidal (𝒢 r) (D r) hn J₁ ρ)
    (hsub : letI := (D r).topology
      SmoothRep.IsSubrepresentation τ.obj ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn hJ₁).obj ρ))
    {u : Equiv.Perm (Fin r)}
    (hu_inc : ∀ i, StrictMono (fun a : Fin ((kpRootShape r I).size i) =>
      u ((kpRootShape r I).index i a)))
    (g : (𝒢 r).Extension) (hgP : projection (𝒢 r) g = GeneralLinear.permutation r F u)
    (hg : ∀ y : (𝒢 r).Extension,
      y ∈ kpStandardLevi (𝒢 r) J₂ ↔ g⁻¹ * y * g ∈ kpStandardLevi (𝒢 r) J₁)
    (hsq : letI := (D r).topology
      τ.obj.IsSubquotient
        ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn hJ₂).obj ((conjugationFunctor g hg).obj ρ))) :
    ∃ P : Fin (kpRootShape r I).length → Fin (kpRootShape r I).length →
        Multiset (KPWeakClass hn K H c D ε),
      IsKPSupportMatrix hn hA K H c D ε (kpRootShape r I) π P ∧
        ((∀ i j, i ≠ j → P i j = 0) → u ∈ Geometric.blockWeyl (kpRootShape r I)) := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  obtain ⟨S₁, hS₁⟩ := Aubert.exists_refinement_of_cuts_subset (kpRootShape r I) (kpRootShape r J₁)
    (kpRootShape_cuts_subset hJ₁)
  obtain ⟨S₂, hS₂⟩ := Aubert.exists_refinement_of_cuts_subset (kpRootShape r I) (kpRootShape r J₂)
    (kpRootShape_cuts_subset hJ₂)
  let e₁ := kpShapeLeviEquiv (𝒢 r) (D r) J₁ hS₁.symm
  let e₂ := kpShapeLeviEquiv (𝒢 r) (D r) J₂ hS₂.symm
  let ρ₂ := (conjugationFunctor g hg).obj ρ
  let X₁o := SmoothRep.pullback e₁.symm ρ
  let X₂o := SmoothRep.pullback e₂.symm ρ₂
  have hgB : ∀ y : (𝒢 r).Extension, y ∈ leviPreimage ((kpRootShape r I).flatten S₂) (𝒢 r) ↔
      g⁻¹ * y * g ∈ leviPreimage ((kpRootShape r I).flatten S₁) (𝒢 r) := by
    rw [hS₁, hS₂]
    exact hg
  let eg : (conjugationFunctor g hgB).obj X₁o ≅ X₂o :=
    conjugationPullbackShapeIso (𝒢 r) (D r) hS₁.symm hS₂.symm g hg hgB ρ
  have hX₁o : X₁o.IsIrreducible := (smoothPullback_isIrreducible_iff _ ρ).mpr hρ
  have hρ₂ : ρ₂.IsIrreducible := (smoothPullback_isIrreducible_iff _ ρ).mpr hρ
  have hX₂o : X₂o.IsIrreducible := (smoothPullback_isIrreducible_iff _ ρ₂).mpr hρ₂
  -- The embedding of `τ` into the relative induction of `X₁`.
  have hτirr : τ.obj.IsIrreducible := hτ.1
  let : τ.obj.representation.IsIrreducible := hτirr
  let : Nontrivial τ.obj := CuspidalSupport.nontrivial_of_isIrreducible τ.obj.representation
  have hsq₁ := hsub.isSubquotient
  obtain ⟨f, hf⟩ := hsub
  let eS := (kpLeviInduction.{u, u} (𝒢 r) (D r) hn hJ₁).mapIso
    (SmoothRep.pullbackSymmIso e₁.symm ρ).symm
  let eR := refinedCoveredInductionKPLeviIso (𝒢 r) (D r) hn (kpRootShape r I) S₁ hJ₁ hS₁.symm rfl
    X₁o
  let eRefl := CuspidalSupport.smoothRepPullbackReflIso
    ((refinedCoveredInductionFunctor.{u, u} (kpRootShape r I) S₁ (𝒢 r) (D r) hn).obj X₁o)
  let ι : τ.obj ⟶ (refinedCoveredInductionFunctor.{u, u} (kpRootShape r I) S₁ (𝒢 r) (D r)
      hn).obj X₁o := f ≫ eS.hom ≫ eR.inv ≫ eRefl.hom
  have hιinj : Function.Injective (SmoothRep.hom ι) :=
    (SmoothRep.hom_hom_injective eRefl).comp ((SmoothRep.hom_hom_injective eR.symm).comp
      ((SmoothRep.hom_hom_injective eS).comp hf))
  have hι : ι ≠ 0 := by
    intro h0
    exact LinearMap.ne_zero_of_injective hιinj
      (congrArg (fun f => (SmoothRep.hom f).toLinearMap) h0)
  -- Genuineness of the two data.
  let instZero := refinedCoveredInduction_preservesZeroMorphisms (kpRootShape r I) S₁ (𝒢 r) (D r) hn
  let adj := refinedCoveredFirstAdjunction (kpRootShape r I) S₁ (𝒢 r) (D r) hn
  let φ := (adj.homEquiv τ.obj X₁o).symm ι
  have hφ : φ ≠ 0 := by
    intro h0
    apply hι
    have hι' : ι = adj.homEquiv τ.obj X₁o φ := ((adj.homEquiv τ.obj X₁o).apply_symm_apply ι).symm
    rw [hι', h0, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  have hφ' : SmoothRep.hom φ ≠ 0 := fun h0 => hφ (congrArg (fun f => SmoothRep.ofHom f) h0)
  let : X₁o.representation.IsIrreducible := hX₁o
  have hφs : Function.Surjective (SmoothRep.hom φ) :=
    (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom φ)).resolve_right hφ'
  have hgen₁ : genuineSmoothProperty
      (leviCoefficientInclusion (𝒢 r) ((kpRootShape r I).flatten S₁)) ε X₁o :=
    GenuineSmoothRep.property_of_surjective _ ε φ hφs
      (genuineSmoothProperty_refinedCoveredFineJacquet (𝒢 r) (D r) hn ε (kpRootShape r I) S₁ τ)
  let X₁ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε ((kpRootShape r I).flatten S₁) :=
    ⟨X₁o, hgen₁⟩
  have hgen₂ : genuineSmoothProperty
      (leviCoefficientInclusion (𝒢 r) ((kpRootShape r I).flatten S₂)) ε X₂o :=
    GenuineSmoothRep.property_of_injective _ ε eg.inv (SmoothRep.hom_hom_injective eg.symm)
      (genuineSmoothProperty_conjugationFunctor (𝒢 r) (D r) ε g hgB X₁o hgen₁)
  let X₂ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε ((kpRootShape r I).flatten S₂) :=
    ⟨X₂o, hgen₂⟩
  -- Quasicuspidality of the first datum.
  have hX₁c : IsKPLeviQuasicuspidal (𝒢 r) (D r) hn ((kpRootShape r I).flatten S₁)
      X₁o.representation :=
    isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape (𝒢 r) (D r) hn J₁ hS₁.symm X₁o
      (IsKPStandardCuspidal.of_iso (𝒢 r) (D r) hn (SmoothRep.pullbackSymmIso e₁.symm ρ).symm hρc)
  -- The block-preserving conjugating element given by cuspidal theory in `M̃_I`.
  have hρ₂c : IsKPStandardCuspidal (𝒢 r) (D r) hn J₂ ρ₂ :=
    IsKPStandardCuspidal.of_conjugate (𝒢 r) (D r) hn kpLeviParabolicGeometry
      kpLeviParabolicStages kpLeviCuspidalGeometricLemma (Finset.subset_univ J₁)
      (Finset.subset_univ J₂) ρ ρ₂ hρc g (by rw [kpStandardLevi_univ]; trivial) ⟨u, hgP⟩ hg
      ⟨Iso.refl _⟩
  obtain ⟨x, hxI, ⟨v, hxP⟩, hx, ⟨ex₀⟩⟩ :=
    (kpLeviCuspidalTheory F r n (𝒢 r) (D r) hn I).2.2.1 J₁ J₂ hJ₁ hJ₂ ρ ρ₂ τ.obj hρ hρc hρ₂ hρ₂c
      hτirr hsq₁ hsq
  have hvB : v ∈ Geometric.blockWeyl (kpRootShape r I) := by
    have h1 : projection (𝒢 r) x ∈ (kpRootShape r I).leviSubgroup F := hxI
    rw [hxP] at h1
    exact (CuspidalSupport.permutation_mem_levi_iff _ v).mp h1
  have hxB : ∀ y : (𝒢 r).Extension, y ∈ leviPreimage ((kpRootShape r I).flatten S₂) (𝒢 r) ↔
      x⁻¹ * y * x ∈ leviPreimage ((kpRootShape r I).flatten S₁) (𝒢 r) := by
    rw [hS₁, hS₂]
    exact hx
  have hu : CuspidalSupport.ConjugatesLevi (F := F) ((kpRootShape r I).flatten S₁)
      ((kpRootShape r I).flatten S₂) u := by
    rw [hS₁, hS₂]
    exact conjugatesLevi_of_conj_mem_iff (𝒢 r) hgP hg
  have hv : CuspidalSupport.ConjugatesLevi (F := F) ((kpRootShape r I).flatten S₁)
      ((kpRootShape r I).flatten S₂) v := by
    rw [hS₁, hS₂]
    exact conjugatesLevi_of_conj_mem_iff (𝒢 r) hxP hx
  let ex : (conjugationFunctor x hxB).obj X₁o ≅ X₂o :=
    conjugationPullbackShapeIso (𝒢 r) (D r) hS₁.symm hS₂.symm x hx hxB ρ ≪≫
      (SmoothRep.pullbackFunctor e₂.symm).mapIso ex₀.symm
  exact exists_isKPSupportMatrix_of_conjugateData hn K H c D ε hA hmd (kpRootShape r I) hB π hπ m
    ω τ hτ S₁ S₂ X₁ X₂ hX₁o hX₁c hX₂o ι hι hu hu_inc g hgP hgB eg hv hvB x hxP hxB ex

end Family

end Langlands.KazhdanPatterson
