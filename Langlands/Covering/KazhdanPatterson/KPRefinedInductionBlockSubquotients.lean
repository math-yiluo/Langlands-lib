import Langlands.Covering.KazhdanPatterson.KPRefinedInductionNonzeroMaps
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalencePowerRestriction
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.KPOppositeMultiplicityOneReduction
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Representation.Category.SubquotientTransfer
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Tensor.ExternalSubquotient
import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport

/-! # Block factors of a metaplectic tensor product inside a relative induction

Let `B` be a block shape of `r`, `S` a refinement of its blocks and `C = B.flatten S`. Let `τB`
be a metaplectic tensor product on the covered Levi of `C` and `R` its relative normalized
induction to the covered Levi of `B`; let `τS i` be metaplectic tensor products on the covered
Levis of the `S i`, with normalized block inductions `IS i`, all of the same irreducible fine
factors.

* `exists_isKPWeaklyEquivalent_of_isSubquotient_powerRestriction`: let `π` be an irreducible
  genuine representation of a cover of `GL_s` and `A` a genuine representation of finite length.
  If an irreducible summand of the restriction of `π` to the determinant-power preimage is a
  subquotient of the restriction of `A`, then `π` is weakly equivalent to an irreducible genuine
  subquotient of `A`.
* `exists_blockSubquotients_of_isSubquotient_refinedInduction`: if a metaplectic tensor product
  `Y` of irreducible genuine block representations `X i` on the covered Levi of `B` is a
  subquotient of `R`, then `Y` is also a metaplectic tensor product, for the same character, of
  irreducible genuine subquotients `X' i` of the `IS i`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)
open Clifford (piRepresentation)

universe u

attribute [local instance] trivialCoefficientAction

section Block

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n s : ℕ}

set_option maxHeartbeats 800000 in
/-- **Weak equivalence from a common summand on the power preimage.** Let `π` be an irreducible
genuine representation of a cover of `GL_s` and `A` a genuine representation of finite length.
If an irreducible subrepresentation `U` (an atom) of the restriction of `π` to the
determinant-power preimage `N` is a subquotient of the restriction of `A` to `N`, then some
irreducible genuine subquotient `E` of `A` is weakly equivalent to `π`. -/
theorem exists_isKPWeaklyEquivalent_of_isSubquotient_powerRestriction (hs : 0 < s)
    (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hπ : letI := D.topology; π.obj.IsIrreducible)
    (hA : letI := D.topology; A.obj.HasFiniteLength)
    (U : letI := D.topology
      Subrepresentation (π.obj.representation.comp
        ((determinantPowerSubgroup n s F).comap (projection σ)).subtype))
    (hU : IsAtom U)
    (hUA : letI := D.topology
      WeylBranchPieces.IsSubquotient (A.obj.representation.comp
        ((determinantPowerSubgroup n s F).comap (projection σ)).subtype) U.toRepresentation) :
    letI := D.topology
    ∃ E : KPGenuineSmoothRep.{u, u} σ D.topology ε,
      E.obj.IsIrreducible ∧ E.obj.IsSubquotient A.obj ∧
        IsKPWeaklyEquivalent (inl σ) (projection σ) D.continuous_projection (projection_inl σ)
          n hn ε π E := by
  let : TopologicalSpace σ.Extension := D.topology
  let N := (determinantPowerSubgroup n s F).comap (projection σ)
  let : N.Normal := inferInstanceAs (((determinantPowerSubgroup n s F).comap (projection σ)).Normal)
  let : (determinantPowerSubgroup n s F).FiniteIndex := determinantPowerSubgroup_finiteIndex n hn s
  let : N.FiniteIndex :=
    inferInstanceAs (((determinantPowerSubgroup n s F).comap (projection σ)).FiniteIndex)
  let J := SmoothRep.restrictSubgroupFunctor.{u, u} N
  have hJ := SmoothRep.restrictSubgroupFunctor_mapsShortExactIntertwiners.{u, u} N
  let : J.PreservesZeroMorphisms :=
    Aubert.General.RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners J hJ
  have hUirr : U.toRepresentation.IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom U hU
  let Dρ := SmoothRep.subrepresentation (J.obj π.obj) U
  have hDirr : Dρ.IsIrreducible := hUirr
  have hDA : SmoothRep.IsSubquotient Dρ (J.obj A.obj) :=
    SmoothRep.isSubquotient_iff_representation.mpr hUA
  obtain ⟨E, hEirr, hEA, hDE⟩ :=
    ObjectRepFiltration.exists_irreducible_subquotient_of_image hA J hJ hDirr hDA
  have hss : IsSemisimpleRepresentation (E.representation.comp N.subtype) :=
    FiniteIndexRestriction.isSemisimpleRepresentation_comp E.representation N hEirr
  have hDE' : WeylBranchPieces.IsSubquotient (E.representation.comp N.subtype)
      U.toRepresentation :=
    SmoothRep.isSubquotient_iff_representation.mp hDE
  obtain ⟨f, hf⟩ := WeylBranchPieces.exists_surjective_of_isSemisimple hss hDE'
  let E' : KPGenuineSmoothRep.{u, u} σ D.topology ε :=
    ⟨E, GenuineSmoothRep.property_of_subquotient _ ε hEA A.property⟩
  let g : IntertwiningMap (E'.obj.representation.comp N.subtype)
      (π.obj.representation.comp N.subtype) :=
    (WeylBranchPieces.subtypeMap U).comp f
  have hg : g ≠ 0 := by
    have : Nontrivial U.toSubmodule := by
      have := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hUirr
      exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) U.toRepresentation.asModule
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : U.toSubmodule)
    obtain ⟨x, rfl⟩ := hf v
    exact hv (Subtype.ext (congrArg (fun T => T x) h0))
  exact ⟨E', hEirr, hEA, isKPWeaklyEquivalent_of_powerRestrictionIntertwining hn (inl σ)
    (projection σ) D.continuous_projection (projection_inl σ) ε π E' hs
    (projection_surjective σ) hπ hEirr g hg⟩

end Block

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : Geometric.BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)

variable (hn : (n : F) ≠ 0)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1) (hm₀ : ∀ g, m₀.cochain g = 1)
  (τS : ∀ i : Fin B.length,
    KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε (S i))
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "IS" => fun i => (kpNormalizedInduction ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (τS i)

include hS hC hm hmᵢ hm₀ in
set_option maxHeartbeats 3200000 in
/-- **Replacing the block factors inside the relative induction.** Under the hypotheses of
`exists_refinedInduction_piEquiv_blockInduction`, let `Y` be a metaplectic tensor product, for
the same character `ω`, of irreducible genuine representations `X i` on the covered Levi of `B`.
If `Y` is a subquotient of the relative normalized induction of `τB`, then `Y` is also a
metaplectic tensor product, for `ω`, of irreducible genuine subquotients `X' i` of the normalized
block inductions of the `τS i`. -/
theorem exists_blockSubquotients_of_isSubquotient_refinedInduction (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB)
    (hcompat : RefinedPowerCentralCompatible B S K H c m hB ε D τS ω)
    (X : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    (hX : ∀ i, letI := (D (B.size i)).topology; (X i).obj.IsIrreducible)
    (Y : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B)
    (hY : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA
      (fun i => D (B.size i)) hB X ω Y)
    (hsq : letI := (D r).topology
      Y.obj.IsSubquotient ((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj)) :
    ∃ X' : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε,
      (∀ i, letI := (D (B.size i)).topology
        (X' i).obj.IsIrreducible ∧ (X' i).obj.IsSubquotient ((IS) i).obj) ∧
      IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA
        (fun i => D (B.size i)) hB X' ω Y := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  obtain ⟨k, hk, ⟨e⟩⟩ := exists_refinedInduction_piEquiv_blockInduction B S K H c m hB hn ε D
    mᵢ m₀ hS hC hm hmᵢ hm₀ τS α hr hG hskew hrad ωS hτS hα ω τB hτB hcompat
  obtain ⟨-, -, f₀, x₀, hx₀⟩ := id hY
  let P := fun i => powerFactorPreimage B n κ H c i
  have hPf : ∀ i, (P i).FiniteIndex := fun i => by
    have := determinantPowerSubgroup_finiteIndex n hn (F := F) (B.size i)
    exact inferInstanceAs ((determinantPowerSubgroup n (B.size i) F).comap
      (projection (twistedBlockCocycle B κ H c i))).FiniteIndex
  have hPn : ∀ i, (P i).Normal := fun i =>
    inferInstanceAs ((determinantPowerSubgroup n (B.size i) F).comap
      (projection (twistedBlockCocycle B κ H c i))).Normal
  -- the nonzero intertwiner from the external tensor product of the restricted `X i`
  let w := blockPowerTensorPullback B K H c hn D ε m hB X
    (Y.obj.representation.comp (coveredLeviPowerSubgroup B n σ).subtype) (SmoothRep.hom f₀)
  have hw : w ≠ 0 := fun h0 => hx₀ (congrArg (fun T => T x₀) h0)
  -- restrict it to a tensor product of irreducible summands of the restrictions
  have hatoms : ∀ i, ∃ (a : ℕ) (W : Fin a → Subrepresentation
      ((X i).obj.representation.comp (P i).subtype)),
      (∀ l, IsAtom (W l)) ∧ (⨆ l, (W l).toSubmodule) = ⊤ := fun i => by
    have := hPn i
    have := hPf i
    exact FiniteIndexRestriction.exists_finite_atoms _ (P i) (hX i)
  choose a W hWat hWtop using hatoms
  obtain ⟨j, hj⟩ := FiniteTensor.exists_comp_externalMap_ne_zero _ W hWtop w hw
  let ρ := fun i => (W i (j i)).toRepresentation
  have hρ : ∀ i, (ρ i).IsIrreducible := fun i =>
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hWat i (j i))
  have hrank : ∀ i, Module.rank ℂ (W i (j i)).toSubmodule ≤ Cardinal.aleph0 := fun i =>
    (Submodule.rank_le _).trans (localSplit_rank_le_aleph0 ((G) (B.size i)) (D (B.size i))
      (X i).obj.representation (X i).obj.isSmooth (hX i))
  have hSchur : ∀ i (φ : (ρ i).IntertwiningMap (ρ i)), ∃ a : ℂ, φ = a • IntertwiningMap.id (ρ i) :=
    fun i φ => (countableDimensionalSchur (ρ i) (hrank i) (hρ i) φ).exists
  have : ∀ i, (ρ i).IsIrreducible := hρ
  have hext : (FiniteTensor.external ρ).IsIrreducible := FiniteTensor.isIrreducible_external ρ hSchur
  let u := w.comp (FiniteTensor.externalMap fun i => WeylBranchPieces.subtypeMap (W i (j i)))
  have hu : Function.Injective u := (Representation.IsIrreducible.injective_or_eq_zero u).resolve_right hj
  -- transport the summand through `Y ⊆ R` and the power equivalence to the block inductions
  have h1 := Langlands.Classification.A6ii.isSubquotient_of_injective u hu
  have h2 := ((SmoothRep.isSubquotient_iff_representation.mp hsq).comp
    (coveredLeviPowerSubgroup B n σ).subtype).comp (coarsePowerQuotient B σ (D r) hn κ H c m hB)
  have h3 := WeylBranchPieces.IsSubquotient.of_surjective
    (Clifford.piProj (fun _ : Fin k =>
      ((((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.comp
          (coveredLeviPowerSubgroup B n σ).subtype).comp
            (coarsePowerQuotient B σ (D r) hn κ H c m hB))) ⟨0, hk⟩)
    (fun v => ⟨fun _ => v, rfl⟩)
  have h5 := WeylBranchPieces.IsSubquotient.of_equiv_left e.symm (h3.trans (h2.trans h1))
  have h6 := WeylBranchPieces.IsSubquotient.of_piRepresentation h5
  have h7 := FiniteTensor.isSubquotient_factor_of_external _ ρ hρ h6
  -- replace every block factor by a weakly equivalent subquotient of the block induction
  have hblock : ∀ i, ∃ E : KPGenuineSmoothRep.{u, u}
      ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε,
      E.obj.IsIrreducible ∧ E.obj.IsSubquotient ((IS) i).obj ∧
        IsKPWeaklyEquivalent (inl ((G) (B.size i))) (projection ((G) (B.size i)))
          (D (B.size i)).continuous_projection (projection_inl ((G) (B.size i))) n hn ε
          (X i) E := fun i =>
    exists_isKPWeaklyEquivalent_of_isSubquotient_powerRestriction (B.positive i) hn
      ((G) (B.size i)) (D (B.size i)) ε (X i) ((IS) i) (hX i)
      (kpNormalizedInduction_obj_hasFiniteLength ((G) (B.size i)) (D (B.size i)) hn ε (S i)
        (τS i) (hτS i).1)
      (W i (j i)) (hWat i (j i)) (h7 i)
  choose E hEirr hEsq hweak using hblock
  exact ⟨E, fun i => ⟨hEirr i, hEsq i⟩,
    IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences B n σ hn (D r) ε κ H c m hA
      (fun i => D (B.size i)) hB hweak hY⟩

end Langlands.KazhdanPatterson
